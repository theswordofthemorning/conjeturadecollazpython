# Tritonas · Clasificación por peso en las potencias de dos

14 de diciembre de 2026 · [Reconstrucción](POTENCIAS.md) · [Progresiones](PROGRESION.md) · [Cobertura](CRUCE_INVERSO.md) · [Recorrido](RECORRIDO.md)

Para **todo k≥1**, las mejoras con peso efectivo g≤36 y defecto d libre ocupan exactamente **2396 clases disjuntas**. El menor índice de esta selección es 2034960286961. Su progresión en exponentes es

    H = 4069920573923 + 300189270593998242 n,    n≥0.

Sin límite sobre g se obtiene que **d≥33**, con igualdad alcanzada. Ningún exponente impar entre 3 y 255 admite mejora. Queda abierta la posición de la primera mejora sin restricción de peso.

## Dominio y peso

Sobre los positivos, T divide al par por dos y envía el impar a (3n+1)/2, aun después de 1. El peso cuenta entradas impares. Para H=2k+1 una mejora de 2ᴴ es una pareja (z,3z+2) con z positivo y 3∣z+1 que alcanza 1 y 1+3^(k+1) en cualquier orden a fecha j<H o en j=H con z<2ᴴ.

Escribir u para el miembro que llega a 1 y v para el otro. Por [reconstrucción](POTENCIAS.md#la-condición-exacta), k≥22 y se corta v después del último impar que deja k+1 impares por consumir. Sean t los pasos consumidos, r su peso, l=j−t, d=2k−l y p el peso de u hasta j. Hay un w positivo tal que

    Tᵗv=2ˡ+w,    Tˡw=1,    peso_l(w)=k+1,    1≤r≤t≤d+1.

Sea A el término aditivo en 2ᵗTᵗv=3ʳv+A y c=A−2ᵗw. Escribimos 3ᴰu=2ʲ−C y 3ᵍz=2ʲ−B. Definimos **g=max(r,D)**, incluso antes de determinar p.

| Orden | D | C | g | B |
|---|---:|---|---:|---|
| Directo, v=3u+2 | r+1 | c+2·3ʳ | r+1 | C |
| Cruzado, u=3v+2 | r−1 | c−2·3^(r−1) | r | c |

## Separación en el camino que llega a uno

**Lema.** Si Tʲu=1 y p<D≤36, entonces

    |3ᴰu−2ʲ| / 2ʲ ≥ 1/16777216.

La fecha j no tiene tope. Para probarlo se reconstruye el camino desde 1. Tras n pasos inversos se tiene un origen x, un exponente b que parte de D−p≥1 y aumenta en uno en cada inversa impar, y q=36−b impares todavía permitidos. Poner h=2ⁿ, M=2²⁴ y a=M·3ᵇ. El valor a estudiar es a·x/h. Una inversa par (x→2x) lo conserva. Una impar (x→(2x−1)/3) lo reduce en a/(2h) y triplica a.

Con q impares por gastar, la mayor disminución posible se acota poniéndolos todos al principio, aun si las integridades lo impidieran. Es la suma geométrica a((3/2)^q−1)/h. Por tanto se puede cerrar un subárbol completo si

    a·x+h ≤ M·h      o bien      (M+1)·h·2^q + a·3^q ≤ a·(x+1)·2^q.

En el primer caso se permanece por debajo o en M−1. En el segundo se permanece por encima o en M+1. Se abren las 36 raíces x=h=1, b=1,…,36. Mientras no se cumpla un corte se sigue la inversa par y, cuando x≡2 módulo tres y q>0, también la impar. Los sitios interiores se comprueban asimismo. Cada uno mantiene su razón por la rama de pares hasta algún corte. En el origen u del camino completo se tiene b=D. Esto prueba el lema si todas las ramas cierran.

[El cálculo](evidencia_margen_peso.txt) visita 232656 sitios hasta profundidad 74. Hay 29 cierres inferiores y 57869 superiores. Un [segundo recorrido](control_margen_peso.py) salta los bloques de pares y recupera exactamente las 57898 raíces y entradas tras impar. [MargenPeso.lean](MargenPeso.lean) prueba la validez de los cortes por inducción y [MargenTreintaSeis.lean](MargenTreintaSeis.lean) verifica el cierre por reducción en el núcleo. Agotar el combustible sin cerrar devuelve falso.

## Por qué p tiene que ser D

La pendiente desde w da 3^(k+1)w≤2ˡ. En particular t+6≤k, pues en otro caso l≤k+6 y 2^(k+6)<3^(k+1) para k≥22. Con M=2²⁴ se obtiene

    4M·3ᵗ ≤ 2ᵗ·3^(k+1) ≤ 2ʲ,     4M·2ᵗw ≤ 2ʲ.

Para la primera desigualdad escribir k=t+6+s. Basta 4M≤2^(t+s)·3⁷ y 2ˢ≤3ˢ, ya que t+s≥16. La segunda usa 4M≤3^(k+1).

El término aditivo A está entre 0 y 3ᵗ. La corrección de c a C tiene valor absoluto a lo sumo 2·3ᵗ. De aquí

    −2ᵗw−2·3ᵗ ≤ C ≤ 3·3ᵗ,     M|C| < 2ʲ.

El lema descarta p<D para D≤36. Si p>D, la pendiente 3ᵖu≤2ʲ daría 3ᴰu≤2ʲ/3, también imposible. En consecuencia **p=D** en todo corte con D≤36. [ProporcionalPeso.lean](ProporcionalPeso.lean) verifica la deducción a partir de las hipótesis del corte. El límite sobre D incluye todos los casos g≤36. La [extensión del margen a D≤38](ORDEN_DIRECTO.md#separación-y-agotamiento) está incorporada en la versión actual de la prueba.

## De los prefijos a las clases

En el caso proporcional, [las cotas de los términos aditivos](PROGRESION.md#cómo-se-encontraron-y-agotaron-los-patrones-de-d-pequeño) dan c>0 y w≤(3/2)ʳ. Se examinan los w desde 1 hasta 2184164. El exceso de impares sobre pares en la primera llegada de w a 1 da d+2, pues todas las vueltas por 1,2 conservan el exceso. El paso anterior al corte impone w+2ᵈ≡2 módulo tres. Los cálculos hasta un entero menor, paso a paso y de dos en dos, coinciden para todo el intervalo. Quedan 797 orígenes con d≥0, el resto indicado y w≤(3/2)^min(d+1,36).

[El control](control_peso_potencias.py) recorre los prefijos en dos sentidos. Por detrás parte del último impar, con c=1−2w. En la poda de c≤0 se permiten a lo sumo min(d+1−t,36−r) impares más. Los pares sólo alejan de cero mientras c sea negativo. En sentido directo, con término parcial a y f impares aún por poner en una longitud total t, el máximo alcanzable es

    3ᶠa + 2^(t−f)(3ᶠ−2ᶠ).

Si no alcanza 2ᵗw+3ʳ−2^(r+1) no hay prolongación admisible. Se exige que C sea un término aditivo de peso D, en un recorrido por posiciones impares y en el otro por paridad del término. Los dos métodos coinciden en la lista de (w,t,r,c,D). Hasta aquí son condiciones necesarias.

Como z≡2 módulo tres y j=2k−d+t, cada patrón exige

    4ᵏ ≡ (B+2·3ᵍ)·2^(d−t)    (mod 3^(g+1)).

Para d<t se usa la inversa modular. El [orden de 4](PROGRESION.md#de-cuatro-patrones-a-tres-clases) da una clase de k módulo 3ᵍ. Se levanta cifra a cifra y se comprueba por exponenciación modular. Se descartan las clases contenidas en alguna anterior. Un contraste invierte las 36 cifras ternarias del índice y mide la unión de los intervalos resultantes. Coinciden las dos medidas.

| g | Patrones de peso g | Clases nuevas | Acumuladas | Densidad acumulada en k |
|---:|---:|---:|---:|---:|
| 1 a 28 | 0 | 0 | 0 | 0 |
| 29 | 1 | 1 | 1 | 1/3²⁹ |
| 30 | 10 | 9 | 10 | 4/3²⁹ |
| 31 | 13 | 9 | 19 | 5/3²⁹ |
| 32 | 39 | 31 | 50 | 166/3³² |
| 33 | 98 | 67 | 117 | 565/3³³ |
| 34 | 254 | 113 | 230 | 1808/3³⁴ |
| 35 | 1135 | 455 | 685 | 5879/3³⁵ |
| 36 | 5459 | 1711 | 2396 | 19348/3³⁶ |

De los [7009 patrones](evidencia_peso_potencias.txt), 6981 son cruzados y 28 directos. Estos últimos aparecen a g=36 y sus clases ya están cubiertas por pesos menores. Basta certificar un testigo cruzado por cada clase retenida.

## Certificados de suficiencia

Cada fila da k inicial entre 0 y 3ᵍ−1, g, d, t, una longitud L≥t, un representante z₀ positivo congruente con 2 módulo tres, w y una fecha h de llegada desde w. Con j=2k−d+t y b=Tᴸ(3z₀+2) se comprueba, entre otras condiciones,

    L≤j≤2k+1,    2^(j−L) mod 3^(g+1)=b,    peso_L(3z₀+2)=g−1,
    Tᵗz₀=w+2^(L−t)b,    peso_t(z₀)=g,    T^(t−1)z₀ impar,
    h+d≤2k,    Tʰw=1,    2 peso_h(w)=h+d+2.

Escribir 2^(j−L)=b+3^(g+1)a. Levantando z₀ a z=z₀+3·2ᴸa se obtiene Tᴸ(3z+2)=2^(j−L) y Tᵗz=w+2^(2k−d). Las vueltas por 1,2 y el levantamiento de w completan la llegada. Si j=H se tiene 3z+2≤2ᴴ y por tanto z<2ᴴ.

[CertificaPeso.lean](CertificaPeso.lean) demuestra que la fila da un patrón para todo k+3ᵍn, n≥0, con d y g conservados. El generador produce una fuente Lean con todas las filas, su validación por el núcleo y un ejemplo explícito para el menor k. Su fila es

    (2034960286961, 36, 42, 43, 58, 547365061383480176, 360361, 258).

Al comenzar en el menor resto de cada clase no hay huecos iniciales. La densidad es 19348/3³⁶ y el período mínimo es 3³⁶, incluso si se permiten excepciones iniciales. En efecto, toda densidad de un conjunto finalmente periódico tiene denominador reducido divisor de su período, y 3 no divide 19348. Los certificados usan d≤59, así que δ₅₉ y el [límite δ](CRUCE_INVERSO.md#enunciado-y-dominio) son al menos 19348/3³⁶.

## Las mejoras en orden directo

Una pregunta distinta es qué k admiten un testigo de la selección con Tʲz=1. Hasta g=36 la respuesta exacta son **27 clases módulo 3³⁶**, con densidad 1/3³³. El menor exponente directo es 12841187261356289. En éste j=H−4 y hay un testigo cruzado a fecha H−10.

La explicación usa [el intercambio de seis pasos](INTERCAMBIOS.md). Para b natural, al poner z=56+192b e y=8+27b se tiene

    T⁶z=3y+2,    peso₆(z)=3,    T⁶(3z+2)=y,    peso₆(3z+2)=1.

Para todo g≥6 hay equivalencia entre un patrón proporcional directo desde z de peso efectivo g+2 a fecha 6+j y un patrón cruzado desde y de peso g a fecha j con 6+j≤H. En ambos se fija el mismo k y el mismo defecto d. En efecto, el impar que determina el corte en el camino directo está después de los seis primeros pasos, pues el peso exigido hasta él es g+1. Se restan seis pasos tanto a la fecha como al prefijo y se conservan la cola y w. En sentido inverso, si 6+j=H, la cota 3y+2≤2ʲ asegura z<2ᴴ. Es el teorema `seis` en [DirectasPeso.lean](DirectasPeso.lean).

En los 28 patrones directos de la enumeración, la ecuación 3ᴰz=2ʲ−C da z≡56 módulo 64, pues j≥t≥6. Como z≡2 módulo tres, necesariamente z=56+192b. Al quitar el intercambio quedan exactamente los 28 patrones cruzados de g=34 con t+6≤d+1. También se comprueba la correspondencia partiendo de estos últimos. Al añadir el intercambio,

    (w,t,r,c,D) → (w,t+6,r+1,64c+2·3ʳ,r+2).

La fórmula de c se sigue de 3(3z+2)=64y−2. Los patrones de partida se distribuyen en 19 clases módulo 3³⁴. Para cada patrón hay nueve levantamientos de su resto inicial a módulo 3³⁶. La condición y≡8 módulo 27 elige exactamente uno por el orden de 4, usando 3³⁴y=2ʲ−c. El [control](control_directas_peso.py) coteja la elección con el cálculo de la clase directa.

Dos patrones dan el mismo resto 56452138729677851. Los [27 restos distintos](evidencia_directas_peso.txt) se agrupan en 23 solitarios y dos parejas módulo 3³⁵. Por tanto 3³⁵ no es período, ni siquiera final, pues faltan levantamientos en cada grupo. El período mínimo es 3³⁶, ya que cualquier otro período junto a éste daría su máximo común divisor por traslaciones en el grupo de restos.

[DirectasDatos.lean](DirectasDatos.lean) certifica las 28 progresiones desde el menor resto correspondiente. Con la fila cruzada y el índice k del levantamiento se guarda una cifra i entre 0 y 8. Se evalúa 2^(j−L) módulo 3^(g+3), dos potencias de tres más que en el certificado cruzado. Así queda determinado a módulo nueve en el levantamiento y=y₀+3·2ᴸa. Se verifica y₀+3·2ᴸi≡8 módulo 27 y se aplica la equivalencia. Para prolongar se usa el peso directo g+2. Hasta este tope, todo testigo directo puede sustituirse por otro cruzado seis pasos antes. En [cuatro progresiones de peso 38](PREFIJO_PESO.md) se obtiene la sustitución aun sin intercambio ordinario. La [clasificación directa ampliada](ORDEN_DIRECTO.md) demuestra que todos se pueden sustituir hasta peso 38.

## Límites sin restringir el peso

Si d≤34, entonces g≤t+1≤d+2≤36. Sólo aparecen los cuatro patrones de d=33, que dan [las tres progresiones](PROGRESION.md#de-cuatro-patrones-a-tres-clases) desde sus primeros restos. Esto vale para todo k. En particular d≥33 es óptimo, d=34 es imposible y 2³³ divide a W=2ᵈw.

Con sólo el exceso y el resto ternario, el [primer w admisible](evidencia_margen_peso.txt) para d≥33 es 60975, y para d≥35 es 77031. El mínimo de W es 523771261747200, alcanzado en la primera progresión de d=33. En la otra región, d≥35, la pendiente implica

    w ≤ 4ᵏ/(3^(k+1)·2³⁵).

Hasta k=127 su parte entera es a lo sumo 71457, menor que 77031. En k=128 la cota sube a 95276 y ya no basta para excluir. Como las tres clases de d=33 empiezan más tarde, **no hay mejora para 1≤k≤127**. Esta conclusión usa el recuento finito y las pruebas anteriores. El [análisis ampliado](ORDEN_DIRECTO.md#exclusión-sin-tope-de-peso) llega a H=269. No decide la convergencia de las parejas restantes.

## Reproducción y alcance

Tras [compilar los módulos de progresiones](PROGRESION.md#verificación-y-límite) con el mismo directorio temporal en `LEAN_PATH`, desde esta carpeta,

```bash
set -eo pipefail
lean --version
for f in MargenPeso MargenTreintaSeis MargenTreintaOcho ProporcionalPeso CertificaPeso DirectasPeso DirectasDatos
do
    lean -j 1 -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
python3 -B control_margen_peso.py --peso 36 --bits 24 | diff -u evidencia_margen_peso.txt -
python3 -B control_peso_potencias.py --peso 36 --salida "$LEAN_PATH/PesosDatos.lean" |
    diff -u evidencia_peso_potencias.txt -
lean -j 3 "$LEAN_PATH/PesosDatos.lean"
python3 -B control_directas_peso.py --peso 36 --salida "$LEAN_PATH/DirectasDatos.lean" |
    diff -u evidencia_directas_peso.txt -
cmp DirectasDatos.lean "$LEAN_PATH/DirectasDatos.lean"
```

Con Lean 4.32.2 se comprobaron el margen para toda fecha, la proporcionalidad bajo las hipótesis indicadas y las 2396 series cruzadas y 28 directas completas. Las consultas de axiomas usan en conjunto propext, Classical.choice y Quot.sound. La exhaustividad de la enumeración, la disjunción, las densidades y los extremos de w usan prueba escrita y cálculo entero. La [salida breve](evidencia_peso_breve.txt) de peso 30 y los controles del margen y de las series directas quedan en la suite de variaciones. Las tablas cruzadas se identifican por SHA-256 y la de orden directo se coteja byte a byte.
