# Revisión independiente de la reunión local con dos relojes — 11-12-2026

Objeto: [cota de reunión al mismo reloj de U](SITIOS_DE_UNION.md#reunión-con-un-sitio-menor-al-mismo-reloj-de-u) y [visitante menor en el mismo intervalo](SITIOS_DE_UNION.md#un-visitante-menor-dentro-del-mismo-intervalo-con-los-dos-relojes-iguales). Codex lo dejó como candidato a paper. Quedaban pendientes dos cosas: contrastar su novedad y revisar la prueba de forma independiente.

## Veredicto

**La prueba es correcta. El resultado no es nuevo en lo que Codex señaló como rasgo propio.** Que la cota valga en cualquier intervalo, sin importar su altura, ya está publicado, con igual número de pasos e igual número de impares, y con mejor exponente: 0,950 frente a 0,972. El resultado sólo añade dos cosas:
- el tercer reloj: el mismo número de uniones en B;
- la restricción a sitios de B.

Es una variante útil como lema interno de Vicuñas. No da para un paper aparte.

## Prueba, paso a paso

1. U tarda entre 1 y 4 pasos y tiene a lo sumo una salida impar, que es la última. De ahí s≤h≤l≤4h y 0≤β≤(3/2)ʰ−1, porque cada impar multiplica β+1 por 3/2 y cada mitad reduce β.
2. Fijado el destino r mód 3^(h+2), las 2ʰ ramas inversas son afines. V consume un trit y A ninguno, así que antes de cada V quedan al menos tres trits para leer la tabla mód 27.
3. Para cada pareja (r,λ):
   - cada palabra aporta λX/M±1 destinos;
   - la unión de las palabras de igual λ cabe en un intervalo de longitud λX+(3/2)ʰ−1.

   El error es O(1) por pareja. Hay a lo sumo 2·3ʰ·K parejas, así que el error total es O(h²3ʰ), uniforme en b.
4. Dado el tipo mód 9, los bits de paridad son justos e independientes (Terras más el teorema chino). Las paradas de U dependen sólo de esos bits. Por eso E√λ≤μ₂ʰ, con μ₂=√(3/8)+(√3+1)/8<1.
5. Las ramas forman una partición de B. Por eso el promedio en r de Σλ^(3/2) es E√λ. Con Hölder (3/2,3) y la concavidad se obtiene eₕ≤K^(1/3)θʰ, con θ=μ₂^(2/3).
6. Con h=⌊ln X/ln(3/θ)⌋ queda O((1+ln X)²X^γ), con γ=0,97214463.

Observaciones menores que no afectan al resultado:
- Como l≥h, K puede tomarse (h+1)(3h+1).
- Los «pasos de Collatz» son pasos del atajo T. Con la función estándar el reloj es l+s, que también coincide.

## Cotejo numérico propio

[`cotejar_reunion_local_independiente.py`](cotejar_reunion_local_independiente.py) está escrito desde cero y no usa los cotejos de Codex. Su salida está en la [evidencia](evidencia_reunion_local_independiente.txt).

- **Raíces inversas.** Las dos raíces de la tabla reproducen U hacia delante para todos los sitios hasta 20000.
- **dₕ.** Coincide en h=1…5 con las fracciones del documento. Hasta h=7 se cumple dₕ≤θʰ y eₕ≤K^(1/3)θʰ.
- **Partición y momento.** El promedio de Σλ vale exactamente 1, lo que confirma la partición. Se cumple E√λ≤μ₂ʰ.
- **e₅.** Vale 60859/65536.
- **Conteo físico en intervalos.** Con anchura 50000, en las alturas 0, 10⁶, 10¹², 10¹⁸, 2¹⁰⁰+12345 y 3⁸⁰+7:

  | h | Predicción | Conteos medidos |
  |---|---|---|
  | 5 | 10318,2 | entre 10314 y 10322 |
  | 6 | 9941,0 | entre 9936 y 9963 |

## Literatura

- **Weaver**, [*A power improvement for uniform Collatz interval compression*](https://rstation.ai/problems/collatz/papers/28/v3), rStation 28 v3, 26-10-2026.
  - Define Gₕ(m) como el supremo, sobre todos los a, del número de pares (Cʰ(x),Jₕ(x)) con a≤x<a+m.
  - Su teorema 1 prueba G_{k²}(m)≤2⁸⁶m^θ/(1+log₂m)^(3/2), con θ=H₂(log₃2)=0,94995.
  - Su teorema A prueba K·m^(θ−γ), con un γ>0 sin valor numérico.
  - En su §6 deduce lo mismo que aquí: en cualquier intervalo de anchura X, salvo O(X^θ) enteros, cada uno tiene un menor del intervalo con igual imagen, igual reloj físico e igual número de impares.
  - Advierte que nada de esto obliga a un origen concreto a tener pareja menor.
- **Antecedentes que cita Weaver:**
  - Garcia y Tal, Acta Arith. 90 (1999), lema 3 y teorema 1, sobre colisiones en intervalos trasladados.
  - Leen (2026), apéndice «Uniform sparsity of orbit sets», con todo exponente mayor que H₂(log₃2).
- **Nuestro preprint.** [Máximo en traslaciones](../../papers/cosecha_20261210/oeis/maximo-traslaciones.tex) ([Zenodo 25075511](https://doi.org/10.5281/zenodo.25075511)) ya cita a Weaver. Su cota elemental A(k)≤Σmin{binom(k,s),3ˢ} da el exponente 0,96538.
- **Trabajos sobre densidad, ninguno uniforme en la posición del intervalo:**
  - Said Duran, septiembre de 2026: los consecutivos se reúnen con densidad uno, conjetura de Gao.
  - Leen, octubre de 2026: tasa Θ(k^(−1/2)), y sincronización en ventanas o(√log n) para casi todo n ([Zenodo 23268754](https://doi.org/10.5281/zenodo.23268754)).
  - Petojević y Tamura, [arXiv 2611.39424](https://arxiv.org/abs/2611.39424): reunión equilibrada para clases 2-ádicas, con cola n^(−1/2).

## El tercer reloj cuesta sólo un factor logarítmico

**Argumento.** Sea k=⌊log₂X⌋ y sea Vₖ(x) el número de visitas a B en los tiempos 1…k. Tomemos dos sitios de B del intervalo con la misma terna (Cᵏ,Jₖ,Vₖ).
- Sus caminos se juntaron por primera vez en un tiempo t₀≤k.
- Ese primer encuentro tiene dos padres unitarios distintos, así que está en B ([dos_entradas](VicunasSitiosDeUnion.lean)).
- Después de t₀ los caminos coinciden. Por tanto también coinciden las visitas a B y los impares que tuvieron antes de t₀.
- Entonces comparten la etiqueta (Uʰ,l,s) a profundidad k: igual destino, igual número de uniones, igual número de pasos e igual número de impares.

**Cota que resulta.** Vₖ sólo toma k+1 valores. Un intervalo de anchura X toca a lo sumo tres bloques diádicos de longitud 2ᵏ, y cada bloque realiza A(k) etiquetas físicas. Por eso las excepciones son a lo sumo 3(k+1)A(k)≤3(k+1)²X^0,96538. Las tres cuentas son iguales y la cota es uniforme en b. Sale del preprint publicado y no necesita la cota de Weaver. Con la cota de Weaver, en el reloj k², el exponente baja a 0,950.

**Lo que conserva el teorema de Codex.** Tiene un reloj de uniones algo más corto, 0,613·log₂X frente a log₂X. A ese reloj el argumento anterior sólo da exponente 0,9788. También conserva la fórmula exacta (2/9)Xeₕ+O(h²3ʰ). Son refinamientos, no un teorema nuevo.

**Cotejo, en la parte 7 del script.** Con X=50000 y k=15, en las seis alturas:
- Ningún grupo de terna igual tiene etiquetas de U distintas a profundidad 15.
- El contador de visitas parte unas 1450 de las cerca de 7400 etiquetas físicas, así que el tercer reloj sí restringe.
- Aun así quedan sólo unas 9310 ternas.

## Por qué no cierra Collatz

Si **todo** sitio mayor que 2 se reuniera con uno menor, Collatz saldría por inducción. La cota no puede dar eso, por dos razones:
- Cada intervalo deja hasta O(X^0,97) sitios sin pareja. Son infinitos en total.
- El mínimo de una hipotética componente ajena a 1 no tiene pareja menor a ningún reloj, así que siempre cae entre esas excepciones.

Lo dicen el propio [apartado](SITIOS_DE_UNION.md#reunión-con-un-sitio-menor-al-mismo-reloj-de-u) («admite sitios excepcionales a todos los relojes») y el §6 de Weaver.

## Uso recomendado

- Mantenerlo en SITIOS_DE_UNION.md como lema de Vicuñas, citando a Weaver y a Leen como precedente de la uniformidad en intervalos.
- Si se publica, que sea como observación en una v2 de *maximo-traslaciones*, no como paper propio.

No se formalizó en Lean. Con la novedad descartada no compensa formalizar densidades y Hölder. La parte finita, dos entradas y entrada en tres, ya está en [VicunasSitiosDeUnion.lean](VicunasSitiosDeUnion.lean).
