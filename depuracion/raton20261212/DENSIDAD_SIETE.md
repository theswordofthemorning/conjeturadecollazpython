# Cuánto cuesta cubrir una proporción de la fase −7

[Construcción y relojes lineales](DIRIGIR_SIETE.md) · [Cigarras y los cuantiles de una pareja](../revision20261210/CIGARRAS_DISTANCIAS_CRECENTES.md) · [Conteos exactos](evidencia_densidad_siete.txt)

## Ley, relojes y enunciado

T divide entre dos en los pares y aplica (3n+1)/2 en los impares. R(x)=9x+2. Fijar A≥132 y tomar la densidad natural entre t impares positivos tales que x=2^A t−7≡11 módulo 15. Esto equivale al parámetro uniforme n≥0 en t=t₀+30n, con t₀ el menor representante positivo admisible. Cada vez que se calcula una densidad, A y el presupuesto adicional entero B≥1 se mantienen fijos. Se admite reloj cero.

* P₁(A,B) mide la fracción en que x y R(x) se encuentran con ambos relojes ≤A+B.
* P_alguna admite cualquiera de Rʲ(x), 1≤j≤7.
* P_todas pide que las ocho ramas coincidan en el mismo paso A+B.

Para el último ensayo da igual, en densidad, pedir siete encuentros físicos separados con el origen bajo el mismo presupuesto. También vale esa equivalencia para el primer ensayo y para el de algún candidato. Se demuestra abajo.

**Escala de cobertura.** En los tres ensayos, para cada 0<α<1 fijo, el menor B que logra una proporción al menos α es Θ_α(A²) cuando A crece. En cambio, en cada ensayo el menor B para que exista al menos una entrada favorable es Θ(A).

**En el intervalo entre ambas escalas.** Hay constantes absolutas positivas c,C,K tales que, para A suficientemente grande y B≥K A,

    c exp(−C A²/B) ≤ P_todas(A,B) ≤ P₁(A,B) ≤ P_alguna(A,B) ≤ 7 exp(−c A²/B).

Para P₁ y P_alguna la cota inferior de esta forma vale ya para B≥16⌊A/33⌋+75. Si B=o(A²) en el rango indicado, el logaritmo del inverso de cada densidad tiene orden A²/B. Las constantes no se han optimizado. Son pruebas escritas que usan la [cota uniforme de Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md). Los resultados de esta nota quedan fuera de Lean.

## Del encuentro físico a un cálculo finito

El peso de la rama j tras i pasos es 2j más la cantidad de salidas impares hasta ese instante, excluida la posición final. Fijar n módulo 2^(B−1). Dentro de cada clase todos los sitios hasta A+B son afines en el parámetro restante. A reloj i con peso s, la pendiente es exactamente

    15 · 2^(A+B−i) · 3^s.

Dos pendientes distintas admiten como máximo un representante que da la igualdad. Hay finitas clases, ramas y parejas de relojes para A,B fijos. Las pendientes iguales exigen el mismo reloj y el mismo peso. Desde una coincidencia así se conserva la igualdad de sitios y de pesos. Por tanto se pueden calcular todas las densidades al tiempo A+B exigiendo también pesos iguales. Esto no elimina posibles encuentros aislados con desfase en enteros concretos.

Tras A+1 pasos quedan ocho progresiones de pendientes impares 15·3^s. El siguiente bit libre del parámetro permite fijar a voluntad la paridad de cualquier rama individual. Se conserva esta ley condicional tras cada bit, incluso al detenerse en un prefijo finito. Las ramas emplean los mismos bits y no se supone independencia entre ellas.

## Límite superior y cuantiles

Para A=132+33q+r, 0≤r<33, el [bloque de la fase −7](FUEGO_ONCE.md#la-fase-7-exige-más-que-a-más-una-constante) da una diferencia absoluta de al menos q+1 entre el origen y cualquier candidato en A. Después del paso adicional que fija la imparidad de t la diferencia es al menos q y a lo sumo 11q+48. En particular, para A grande, todas las diferencias iniciales están entre c₀ A y C₀ A, con c₀>0.

En un paso posterior la diferencia firmada de pesos se conserva si las paridades coinciden. Si son opuestas cambia en ±1 con igual probabilidad. Para una variación acumulada S en N pasos se tiene E exp(λS)≤exp(Nλ²/2), al iterar el límite condicional cosh(λ)≤exp(λ²/2). Optimizar en λ da P(S≥g)≤exp(−g²/(2N)) y lo mismo para −S. Para fundirse hay que compensar la diferencia inicial. Con N=B−1 y sumando sobre los siete candidatos se obtiene la cota superior. Si N=0 y q>0 no hay fusión equilibrada.

A la inversa, al tiempo A+1 escribir una pareja como u y 3^g u+D, ordenando por peso. Las posiciones negativas al tiempo A tienen módulo ≤136. Un paso más da |D|≤C₁3^g con C₁ absoluto. La cota uniforme de Cigarras da para cada pareja una probabilidad de fallo ≤C₂(1+A)/√N cuando N≥1. La suma da el mismo orden para P_todas complementaria. Tomar N suficientemente grande en proporción a A² prueba el límite superior de cada cuantil. El inferior se deduce de la estimación exponencial.

La existencia de alguna entrada favorable en tiempo lineal incluso para las siete ramas, y la cota inferior para toda entrada aun con relojes independientes, están en [la construcción](DIRIGIR_SIETE.md) y [la prueba de fuego](FUEGO_ONCE.md).

## Una cota inferior para encuentros tempranos

Se necesita una estimación por debajo del tiempo habitual. En una pareja de sitios u y 3^g u+D de diferencia de pesos g≥0, el parámetro u tiene pendiente impar en los bits libres. Sea F el primer instante adicional en que coinciden sitios y pesos. Para ciertas constantes absolutas K₁,c₁,C₃ positivas se cumple

    N ≥ K₁ [1+g+ln(2+|D|)]   ⇒   P(F≤N) ≥ c₁ exp(−C₃ g²/N).

**Llegar al mismo peso.** Para g=0 basta Cigarras tomando K₁ grande. Para g≥1, detener el proceso de diferencias al tocar 0 o 2g. En un nivel i>0, si hay paridades iguales se conserva la ley justa. Cuando difieren, cambiar provisionalmente la probabilidad de bajar a (1+δ)/2 y la de subir a (1−δ)/2, con 0<δ≤1/2. La paridad opuesta se conoce a partir del estado antes de elegir el bit. Por tanto esta elección modifica sólo el signo del cambio. La [espera media para que cambie el nivel](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md#el-reloj-hasta-el-próximo-nivel-cero) sigue siendo a lo sumo eᵢ+2, con eᵢ=ν₂(3ⁱ−1).

El paseo observado sólo en cambios llega a 0 antes de 2g con probabilidad al menos 1/2. En efecto tiene deriva negativa y sale casi seguramente del intervalo finito. Partiendo de una visita a i, la probabilidad de no volver es al menos δ. Tras bajar, la probabilidad de recuperar un nivel en el paseo sin bordes es (1−δ)/(1+δ). Se obtiene resolviendo la recurrencia de llegada con borde inferior finito y enviando ese borde a menos infinito. Multiplicar la probabilidad de bajar por la de no recuperar da δ. Por tanto las visitas esperadas a cada nivel se acotan por 1/δ. Como Σ_{1≤i<2g}(eᵢ+2)≤9g, el tiempo medio de salida es ≤9g/δ.

Fijar una constante η pequeña, positiva y menor que 1/2. Tomar δ=36g/(η N) y exigir K₁≥72/η. Por la cota de la media, con probabilidad al menos 1/4 se sale por cero en T≤η N. En cada prefijo que logra esa salida hay g bajadas más que subidas. La razón de su probabilidad modificada a la original es

    (1+δ)^g (1−δ²)^(número de subidas) ≤ exp(δg).

Sumando sobre los prefijos disjuntos de primera salida, la ley original da probabilidad al menos exp(−δg)/4.

**Cerrar la distancia restante.** A la llegada a cero se cancelan los coeficientes de u. La expresión afín de una palabra de T pasos tiene numerador aditivo entre 0 y 3^T. Por ello la distancia restante D′ cumple |D′|≤3^T(|D|+2). Condicionalmente queda un parámetro de pendiente impar. Cigarras a peso igual limita el fallo en los N−T pasos restantes por

    C₄ [1+√(ln(4+|D|)+T ln 3)]/√(N−T).

Elegir primero η suficientemente pequeña y después K₁ suficientemente grande hace esta expresión ≤1/2. Se obtiene la estimación anunciada con c₁=1/8 y C₃=36/η. No se ha condicionado el futuro a un encuentro en un tiempo prefijado.

## Siete éxitos que dependen de los mismos bits

Para una pareja de la fase −7 se tiene g=O(A) y ln(2+|D|)=O(A) al tiempo A+1. La estimación anterior ya da la cota inferior para P₁ si B≥K A. Si 16⌊A/33⌋+75≤B<K A, la [clase de Lean](FaseSiete.lean) pesa al menos 2^(−16⌊A/33⌋−74). Como A≤K A²/B en ese rango, esto extiende la cota ajustando la constante exponencial.

Para las siete parejas probamos por inducción la siguiente afirmación. Para cada j=0,…,7 existen constantes positivas aⱼ,bⱼ y enteros Rⱼ≥0, independientes de A, tales que para cualquier entero A≤n≤A², al cabo de Rⱼ n pasos después de A+1 los primeros j candidatos se han reunido de forma equilibrada con el origen con probabilidad al menos

    aⱼ exp(−bⱼ A²/n).

Empezar con R₀=0, a₀=1 y b₀=1. Una vez elegidas las constantes para j, el tiempo usado es S=Rⱼ n. La diferencia de pesos de la siguiente pareja en ese instante, sin condicionar, tiene módulo ≤Hⱼ A salvo en un conjunto de probabilidad a lo sumo

    2 exp(−(Hⱼ−C₀)² A²/(2Rⱼ n)).

Si Rⱼ=0 basta Hⱼ≥C₀. En otro caso tomar Hⱼ suficientemente grande para que la excepción cueste como máximo la mitad de la garantía anterior, usando A²/n≥1. Esto conserva al menos la mitad de los prefijos favorables sin exigir independencia entre parejas.

Sobre los prefijos restantes el nuevo aditivo D cumple ln(2+|D|)≤Cⱼ(A+S+1). Para verlo, quitar el término común proporcional a t en los dos sitios del paso A. Quedan centros de módulo ≤136. Al seguir las operaciones de cada palabra durante S+1 pasos, cada término restante tiene módulo ≤137·3^(S+1). Al restar con el factor 3^g se cancelan los coeficientes de t, con g≤Hⱼ A. La cota resulta también para prefijos con paridades atípicas.

Por ello se puede elegir un entero Mⱼ fijo para que los Mⱼ n pasos siguientes satisfagan la hipótesis de la estimación de una pareja. En cada prefijo guardado la probabilidad condicional de éxito es al menos c₁ exp(−C₃ Hⱼ² A²/(Mⱼ n)). Las reuniones anteriores persisten. Multiplicar las cotas y poner R_{j+1}=Rⱼ+Mⱼ completa la inducción.

Finalmente elegir n=min(A²,⌊(B−1)/R₇⌋). Para B≥K A con K suficientemente grande vale n≥A. Si n=A² queda una cota positiva constante. En otro caso A²/n≤4R₇ A²/B. Esto demuestra la cota inferior común.

## Control independiente del período

En B=20 el período tiene 524 288 clases de t admisible. Los [resultados enteros](evidencia_densidad_siete.txt) cuentan el ensayo de algún candidato.

| A | Clases con encuentro | Primer margen con alguna clase |
|---:|---:|---:|
| 132 | 31 081 | 11 |
| 134 | 25 769 | 10 |
| 165 | 17 148 | 12 |
| 264 | 641 | 16 |
| 462 | 0 | Ninguno hasta 20 |
| 1122 | 0 | Ninguno hasta 20 |
| 5082 | 0 | Ninguno hasta 20 |

El [primer cálculo](densidad_siete.py) ramifica por bits, funde duplicados y corta cuando los pesos ya no pueden igualarse a tiempo. Se contrasta hasta margen 10 por órbitas directas. El [segundo cálculo](control_densidad_siete.py) usa centros negativos y operaciones por columnas de bits para el período completo hasta 20. Se quitan primero las parejas con diferencia de pesos superior a B. Para las restantes se absorbe la menor potencia de tres de todas ellas en un parámetro Z que sigue recorriendo todos los residuos impares. Las dos rutas concuerdan. Un cero en la tabla expresa densidad cero a ese plazo. Para descartar también coincidencias aisladas se necesita una cota física como la de la prueba de fuego.

Desde este directorio se reproducen por separado.

    python3 -B densidad_siete.py --alturas 132 134 165 264 462 1122 5082 --margen 20 --control 10
    python3 -B control_densidad_siete.py --evidencia evidencia_densidad_siete.txt
