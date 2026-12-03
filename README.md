# ARX-512 (Edición Dual-Ring Endurecida): Cifrado Simétrico Experimental de Bloque de 512 Bits

> **Nota de Rigor Técnico y Seguridad:** Este algoritmo es un **prototipo experimental y educativo** diseñado para estudiar arquitecturas de bloque ancho (512 bits), ejecución en tiempo constante sin tablas de consulta en memoria (anti *cache-timing*), perfiles adaptables de rondas y márgenes frente a amenazas clásicas, cuánticas y criptoanálisis asistido por IA. **No sustituye** a primitivas estandarizadas y auditadas (como AES-256-GCM, ChaCha20-Poly1305, ML-KEM o ML-DSA) en sistemas de producción.

---

## 1. Arquitectura General

- **Tamaño de bloque:** 512 bits (64 bytes), representado como 8 palabras de 64 bits (`[u64; 8]`) en orden **Little-Endian**.
- **Tamaño de clave maestra:** 512 bits (64 bytes), interpretada como 8 palabras `u64` en Little-Endian.
- **Operaciones (*Dual-Ring*):** Combinación híbrida de **ARX en $\mathbb{Z}_{2^{64}}$** (`+`, `<<<`, `^`) e **involuciones cuadráticas *bitsliced* en $\mathbb{F}_2$** (`nl_half_a`, `nl_half_b`). Cero tablas de consulta dependientes de secretos y cero ramas condicionales dependientes de datos secretos.
- **Asimetría por ronda:** Rotaciones y permutaciones alternantes según la paridad pública de ronda (`round_idx & 1`) más inyección de constantes irracionales asimétricas dentro de `mix_layer`.
- **Perfiles de rondas adaptables:**
  - `Profile::Fast`: **16 rondas**
  - `Profile::Balanced`: **24 rondas**
  - `Profile::Paranoid`: **32 rondas**
- **Limpieza segura de memoria:** Las subclaves expandidas (`Arx512`) y estados temporales se borran mediante escrituras volátiles (`ct_zeroize_u64` / `ct_zeroize_bytes` con `compiler_fence(Ordering::SeqCst)`).

---

## 2. Especificación Matemática Resumida

### 2.1 Estado e Inyección de Clave
El estado $S = (w_0, w_1, \dots, w_7) \in (\mathbb{Z}_{2^{64}})^8$.
La operación `AddRoundKey(S, RK_r)` combina cada palabra con la subclave de ronda $RK_r$:
- Índices pares ($i \in \{0,2,4,6\}$): $w_i \leftarrow (w_i + RK_{r,i}) \bmod 2^{64}$
- Índices impares ($i \in \{1,3,5,7\}$): $w_i \leftarrow w_i \oplus RK_{r,i}$

Su inversa exacta `SubRoundKey(S, RK_r)` resta módulo $2^{64}$ en índices pares y aplica $\oplus$ en impares.

### 2.2 Función de Ronda (`mix_layer(S, r)`)
Cada ronda $r$ ejecuta 6 etapas estrictamente biyectivas:
1. **Capa columna ARX:** 2 *Quarter-Rounds* `QR` en `(w0..w3)` y `(w4..w7)` con rotaciones dependientes de $r \bmod 2$.
2. **Involución cuadrática `nl_half_a` ($\mathbb{F}_2$):** actualiza `w0..w3` con términos cuadráticos rotados de `w4..w7` (autoinversa exacta).
3. **Capa diagonal ARX:** 2 `QR` cruzando mitades `(w0,w5,w2,w7)` y `(w4,w1,w6,w3)` con rotaciones dependientes de $r \bmod 2$.
4. **Involución cuadrática `nl_half_b` ($\mathbb{F}_2$):** actualiza `w4..w7` con términos cuadráticos rotados de `w0..w3` (autoinversa exacta).
5. **Inyección de constantes públicas:** `w0 += C(r, 0)` y `w5 ^= C(r, 5)` dentro de la propia ronda.
6. **Permutación por paridad de ronda:** ciclo de 8 palabras distinto para rondas pares (`[3,6,1,4,7,2,5,0]`) e impares (`[5,2,7,4,1,6,3,0]`).

El cifrado completo ejecuta $R$ rondas seguidas de *post-whitening* con $RK_R$. La prueba formal de invertibilidad completa en Lean 4 se encuentra en [proofs/Arx512Invertibility.lean](file:///c:/Users/Hp/Downloads/Cifrado/proofs/Arx512Invertibility.lean).

### 2.3 Key Schedule No Lineal
1. Inicialización con constantes irracionales de 64 bits ($\pi, e, \sqrt{2}, \sqrt{3}, \sqrt{5}, \sqrt{7}, \phi, \ln 2$) y separación de dominio por perfil (`DOMAIN_TAG ^ rounds`), evitando claves débiles triviales (`0x00..00`, `0xFF..FF`).
2. **4 rondas de pre-blanqueo (*pre-whitening*)** con `mix_layer` antes de emitir $RK_0$.
3. **2 pasos completos de mezcla `mix_layer`** por cada subclave $RK_r$ ($r = 0 \dots R$), con inyección de constantes asimétricas y *feedforward* unidireccional desde la clave maestra rotada (usando únicamente índices públicos).

---

## 3. Modelo de Amenaza: Criptoanalisis con IA (Anthropic) y Amenaza Cuántica

- **Mitigación frente a ataques autónomos por IA (informe de Anthropic):**
  - *Möbius Bridge / MITM (AES 7 rondas):* La mezcla Dual-Ring ($\mathbb{Z}_{2^{64}}$ + $\mathbb{F}_2$) elimina invariantes algebraicos puros de un solo anillo y conjuntos delta integrales.
  - *Automorfismos no triviales (HAWK):* Las rotaciones/permutaciones dependientes de paridad de ronda y constantes internas rompen simetrías de traslación.
  - *Recuperación de clave ARX en rondas reducidas (LEA 13 rondas / Salsa20):* El *key schedule* de 4 rondas de pre-blanqueo y 2 pasos por subclave impide desacoplar subclaves adyacentes.
- **Amenaza Cuántica (Grover) e Integración Post-Cuántica:** Con clave de 512 bits, Grover reduce el costo de búsqueda exhaustiva de $O(2^{512})$ a $O(2^{256})$. En producción debe combinarse con intercambio de claves post-cuántico (**ML-KEM**) y un modo autenticado (**AEAD**). Véase el análisis completo en [docs/AES256_COMPARISON.md](file:///c:/Users/Hp/Downloads/Cifrado/docs/AES256_COMPARISON.md).

---

## 4. Estructura del Proyecto

```text
Cifrado/
├── Cargo.toml                           # Configuración del paquete Rust (opt-level=3, LTO thin)
├── README.md                            # Documentación técnica y resultados
├── docs/
│   └── AES256_COMPARISON.md             # Comparativa rigurosa ARX-512 vs. AES-256 y mitigaciones IA
├── proofs/
│   └── Arx512Invertibility.lean         # Prueba formal de invertibilidad algebraica en Lean 4
├── src/
│   ├── lib.rs                           # API pública (#![deny(warnings)])
│   ├── ct.rs                            # Primitivas en tiempo constante y zeroización volátil
│   ├── cipher.rs                        # Núcleo Dual-Ring ARX-512, perfiles y key schedule
│   └── main.rs                          # CLI de verificación, SAC, difusión y benchmarks
└── tests/
    ├── crypt_suite.rs                   # Pruebas funcionales, de borde, SAC y difusión (8 pruebas)
    ├── intensive_cryptanalysis.rs       # BIC, rotacional, MITM/delta-set, automorfismos (7 pruebas)
    └── nist_aes_suite.rs                # AESAVS KAT, Monte Carlo 100k y NIST SP 800-22 (3 pruebas)
```

---

## 5. Compilación y Ejecución

```powershell
$env:RUSTFLAGS="-C target-cpu=native"
cargo test --release
cargo run --release
```

### Resultados Reales Observados (Edición Dual-Ring Endurecida)
- **`cargo test --release`:** **18 passed; 0 failed** (`crypt_suite`: 8, `intensive_cryptanalysis`: 7, `nist_aes_suite`: 3).
- **Difusión (cambio de 1 bit en texto plano, 200 ensayos):** Ronda 1: `43.58%` (`223.13/512`), Ronda 2: `49.96%` (`255.80/512`).
- **SAC (500 ensayos por perfil):**
  - `Fast (16 rounds)`: PT `50.09%`, Key `49.96%`
  - `Balanced (24 rounds)`: PT `49.87%`, Key `50.15%`
  - `Paranoid (32 rounds)`: PT `49.97%`, Key `50.14%`
- **Rendimiento (`200,000` bloques = `12.21 MiB`):**
  - `Fast (16 rounds)`: Enc `322.37 MB/s` (`189.34 ns/blk`), Dec `294.95 MB/s` (`206.93 ns/blk`), 4x-Parallel `321.86 MB/s`
  - `Balanced (24 rounds)`: Enc `184.15 MB/s` (`331.43 ns/blk`), Dec `204.95 MB/s` (`297.80 ns/blk`), 4x-Parallel `228.91 MB/s`
  - `Paranoid (32 rounds)`: Enc `142.73 MB/s` (`427.62 ns/blk`), Dec `153.79 MB/s` (`396.87 ns/blk`), 4x-Parallel `160.58 MB/s`
- **Consistencia temporal (`Key0/PT0` vs `KeyFF/PTAA`):** `Fast` `1.1505x`, `Balanced` `1.0774x`, `Paranoid` `1.0129x`.
