# La fase −7 admite encuentros en tiempo lineal

[Prueba de fuego](FUEGO_ONCE.md) · [Teorema en Lean](FaseSiete.lean) · [Siete a la vez](SieteEnClase.lean) · [Constructor](dirigir_siete.py) · [Densidades](DENSIDAD_SIETE.md)

## Qué se obtiene para cada altura

Usamos T(n)=n/2 para los pares y (3n+1)/2 para los impares, R(x)=9x+2 y los enteros positivos. La familia es x=15k+11, k≥0. En la fase −7 escribimos x=2^A t−7 con t impar positivo, de modo que A=ν₂(x+7). Para cada A basta elegir t impar con 2^A t≡3 módulo 15, suficientemente grande para que x>0.

**Para cada A≥132 existe una progresión infinita de entradas de altura exacta A donde el primer candidato se reúne con el origen en a lo sumo 3A/2+75 pasos.** Los dos relojes pueden ir a la par en este encuentro.

La [obstrucción con relojes independientes](FUEGO_ONCE.md#la-fase-7-exige-más-que-a-más-una-constante) obliga a gastar más de A+L pasos en al menos un reloj si A≥4752+330L. Por tanto el menor margen alcanzable eligiendo la entrada, el salto y los dos relojes es de orden Θ(A) cuando A tiende a infinito. Para obtener una proporción fija de entradas el [margen es de orden Θ(A²)](DENSIDAD_SIETE.md).

**Es posible fijar bits antes de construir la progresión.** Sea h≥1. Partamos de cualquier x de la fase indicada. Todos los

    y = x + 15·2^(A+h) v,    v≥0,

están en la familia 11, imitan exactamente A pasos y conservan t módulo 2^h. Poner

    G(A) = max(⌊A/33⌋, 3−⌊A/33⌋).

Para cada A≥0 y cada h existen l≤16G(A)+22h+52 y 0≤w<2^l tales que **todos los v=w+2^l z**, z≥0, dan

    T^(A+h+l)(y) = T^(A+h+l)(R(y)).

La fracción asegurada entre esas entradas es al menos 2^(−16G(A)−22h−52). En h=1 se fija sólo la imparidad de t. Para A≥132, G(A)=⌊A/33⌋ y el tiempo queda acotado por A+16⌊A/33⌋+75. [Lean, siete, familia y reloj](FaseSiete.lean). La afirmación incluye incluso el caso h=0 si se permite que la imitación se prolongue.

La elección de w importa. Fijar más bits y volver a construir una extensión siempre deja otra decisión pendiente. Que en cada clase binaria exista una subclase donde se cumple la reunión no demuestra la reunión de un entero fijado.

## Cómo dirigir dos ramas

El argumento adapta la [elección de paridades de Vicuñas](../revision20261210/VISITA_CONSTRUIDA.md). Se da una cota independiente de que los sitios iniciales sean grandes o pequeños. La diferencia de peso g≥0 se incorpora en las pendientes. Sean

    X = a+c v,       Y = b+3^g c v,        c impar positivo.
    D = b−3^g a,     |D|+3^g ≤ 2^r.

Se puede elegir una clase v=w+2^l z, 0≤w<2^l, cuyos dos sitios coinciden tras l≤4g+6r+4 pasos. [Lean, dirigir](DirigirOnce.lean). Cada bit fijado selecciona la paridad del primer sitio y deja una pendiente impar en el parámetro restante. Para elegir un residuo módulo 2^l se necesitan l bits. La congruencia se resuelve porque c es impar.

### Bajar un nivel

Escribir p=3^i, i>0, y Y=pX+D. Cuando D es impar, elegir X impar hace Y par y baja el nivel a i−1. El aditivo pasa a (D−p/3)/2. Si D es par, ambos sitios son pares o ambos son impares. El paso común transforma D en D/2 o en (3D+1−p)/2, respectivamente.

Sea e(i)=1+2ν₂(i). Se tiene 2^(e(i)+1) que no divide a 3^i−1. Para i impar, 3^i≡3 módulo 4. Al duplicar i se añade el factor 3^i+1, con a lo sumo dos factores dos porque 3^i es 1 o 3 módulo 8. Esto prueba la cota por inducción.

* Si D no es múltiplo de 2^(e(i)+1), basta escoger pares comunes hasta que D sea impar.
* Si es múltiplo, se escoge un impar común. El nuevo aditivo no puede ser divisible por 2^e(i). Se prosigue con pares comunes.

Se consumen como máximo e(i)+1 pasos con el cambio de nivel incluido. Con S(g)=Σ e(i) para i=1,…,g, se obtiene S(2m)=S(m)+3m y S(2m+1)=S(2m)+1. Por tanto S(g)≤3g. Los g cambios requieren a lo sumo 4g pasos.

La cantidad |D|+p empieza en cada nivel acotada por E=2^r. Durante la preparación no supera 2E porque hay como máximo un paso impar común, situado al principio. Al descender,

    |(D−p/3)/2|+p/3 ≤ (|D|+p)/2 ≤ E.

Esta es la razón por la que no se paga de nuevo un factor de tamaño por cada nivel.

### Cerrar la distancia

A igual peso, ordenar los sitios como a₀ y a₀+n. Con n par positivo elegir ambos pares. Para n impar mayor que 1 elegir a₀≡1 módulo 4 si n≡1, o a₀≡2 si n≡3. En uno o dos pasos se conservan pesos iguales y 4(n′−1)≤3(n−1). Cada tres bloques reducen n−1 al menos a la mitad. Como n≤2^r se llega a n≤2 en 6r pasos a lo sumo. A distancia dos se divide una vez y a distancia uno basta fijar el menor en 4 módulo 8 para llegar juntos en tres pasos. Si la distancia ya era cero, se acabó. [Lean, igual_peso](DirigirOnce.lean).

## El coste después del prefijo

En la rama de −7 hay 22 salidas impares por cada 33 pasos. En la de R(−7)=−61 hay 21. Para 0≤j<33, el peso del origen menos el del visitante, incluyendo los dos impares de ventaja del visitante, está entre −3 y 0. Se comprueban los 33 restos en [volver](FaseSiete.lean). Por tanto los dos sitios tras A pasos son

    a = 3^s t−u,     b = 3^p t−v,      0<u,v≤136,     |s−p|≤G(A).

Tras los h pasos ya elegidos, las pendientes en el nuevo parámetro son 15·3^(s+i) y 15·3^(p+j), donde i,j cuentan los impares de esos pasos. La ventaja g es a lo sumo G(A)+h. Llamar X al sitio de menor peso e Y al otro.

Para cualquier n≥0, si z cuenta las salidas impares en h pasos,

    3^z n ≤ 2^h T^h(n) ≤ 3^z n + 3^h.

Por tanto 2^h X está entre M−136·4^h y M+4^h, donde M es t por la menor potencia de tres ajustada. Para 2^h Y se sustituye M por 3^g M. Restando,

    2^h |Y−3^g X| ≤ 137·3^g·4^h,
    |Y−3^g X|+3^g ≤ 2^(2g+h+8).

El lema de dirección con r=2g+h+8 da 4g+6r+4≤16G(A)+22h+52. [Lean, producto, intervalo_cerca y prolongar](PrefijoOnce.lean). Todo el argumento admite cualquier factor impar positivo C en lugar del 15.

## Todos los candidatos en una misma progresión

Sea x positivo, m≥0, C impar positivo, y fijar n≥0. Definimos

    B₀=m,        B_{j+1}=23 Bⱼ + 100.

Existen m≤L≤B_n y 0≤w<2^(L−m) tales que para cada z≥0, con

    y=x+2^m C(w+2^(L−m) z),

se verifica T^L(y)=T^L(Rʲ(y)) para todo 0≤j≤n. Esto admite cualquier número finito de candidatos. [Lean, agregar y todos](SieteEnClase.lean).

La inducción conserva cada reunión acumulada. Si ya se reunieron hasta Rʲ tras L pasos, la rama j aumenta en 2^L·9ʲC al aumentar una unidad el parámetro libre. Se aplica la regla de dos ramas a esa entrada con A=0, h=L y coeficiente impar 9ʲC. La hipótesis x+7=2^A t admite siempre A=0 y t=x+7. El coste adicional es ≤22L+100. Los encuentros previos persisten por determinismo.

Para n=7 la cota es 3 404 825 447 m+15 476 479 300. Es muy grande. Al tomar m=A+1 y C=15 en la fase −7 quedan fijas la altura exacta y la familia. Se prueba así la existencia de una progresión con los siete encuentros simultáneos por cada A. Para el primer candidato se dispone de la cota mucho menor del inicio.

## Ejemplos y reproducción

Desde este directorio ejecutar `sh comprobar_ocho.sh`. Recompila desde cero con Lean 4.32.2, muestra los axiomas y compara la [evidencia](evidencia_dirigir_siete.txt). El [constructor en Python](dirigir_siete.py) no necesita explorar todas las extensiones, elige los bits por las reglas anteriores. El control verifica la reunión por iteración directa y cuenta las salidas impares. Se probaron los 5146 prefijos impares de 1 a 5 bits con 0≤A≤165, cuatro representantes de cada uno, y alturas adicionales hasta 10 032.

| A | Reloj obtenido para el primero | Reloj común obtenido para los siete |
|---:|---:|---:|
| 132 | 152 | 342 |
| 165 | 185 | 300 |
| 462 | 501 | 918 |
| 1122 | 1191 | 2154 |
| 5082 | 5389 | 9786 |
| 10032 | 10624 | 19848 |

Los relojes son suficientes. La columna de los siete restringe la progresión anterior. En A=165 se puede tomar t=9+30(w+2^134 z) con w=4194396121048449395230397988687458646216. Para todos los z≥0, las ocho trayectorias coinciden al paso 300. El valor de w y la tabla son cálculos enteros comprobables. La formalización general da existencia y cotas, sin seleccionar ese w concreto.
