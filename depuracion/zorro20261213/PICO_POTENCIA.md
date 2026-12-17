# Ratón, Leonas, Cigarras y Vicuñas · Cuántos picos alcanzan una potencia de la escala

17 de diciembre de 2026 · C130, B121 y A120 · [Dos fechas](CAIDA_DIADICA.md) · [Evidencia](evidencia_pico_potencia.txt)

En los positivos usar T(x)=x/2 para x par y (3x+1)/2 para x impar, prolongado tras 1. Sea h=⌊log₂ M⌋ para M entero positivo, p=log₃ 2 y H la entropía binaria en bits. Entre los x≤M cuya primera caída estricta ocurre en h+1 o h+2, medir Pₕ(x)=máx_{0≤i≤h} Tⁱ(x).

**Para 0<λ<1−p fijo, la cantidad con Pₕ(x)>M^(1+λ) tiene orden Θ(M^F/√log M).** El exponente F depende de λ. Poner z=pλ y definir

    G(t)=t H(p+z/t)+(1−t) H(p−z/(1−t)),
    F=máx G(t) para z/(1−p)≤t≤1−z/p.

El mismo orden vale al limitarse a los mínimos o a los aislados mayores que 1 de la red bajo M. **El mayor Pₕ en cada una de las tres poblaciones tiene orden Θ(M^(2−p)).** Estas afirmaciones miden picos de la órbita ordinaria. El coste de una ruta arbitraria a un menor necesita un argumento adicional.

Para λ=3/25, el máximo se obtiene aproximadamente en t=0,5290053156 y F≈0,8775870820. Estos decimales orientan sobre la fórmula. La demostración usa el máximo exacto.

## Las restricciones enteras

Para x>2h escribir rᵢ para el peso de las i primeras paridades, w=rₕ. Si la primera caída ocurre en h+1 o h+2 y Tⁱ(x)≥Y para algún i≤h, entonces

    2ʰ < 2·3^w,      3^w < 4·2ʰ,      2ⁱY < 2M·3^(rᵢ).

En efecto, hasta h se cumple 2ⁱTⁱ(x)≤3^(rᵢ)(x+2i). Se demuestra junto con 2ⁱ<2·3^(rᵢ), usando x≤Tⁱ(x) y 2i<x. La segunda desigualdad de la fila se sigue de la caída y de la cota inferior multiplicativa. La tercera usa 2ⁱTⁱ(x)<3^(rᵢ)(x+2ⁱ) y 2ⁱ≤M. [PesoDelPico](PesoDelPico.lean) certifica estas restricciones.

Por [DosPesos](DosPesos.lean), para un corte i y pesos r y w−r, la cantidad en [0,2^(h+1)) es exactamente 2·binom(i,r)·binom(h−i,w−r). Se agrupan los orígenes por su residuo módulo 2ⁱ y se aplica la biyección a la segunda parte, que tiene paso impar. [CotaPicoPotencia](CotaPicoPotencia.lean) suma esos cargos con las tres restricciones. El resultado, más 2h por los orígenes pequeños, es una cota superior para el total.

## El exponente y el divisor

Tomar Y=⌊M^(1+λ)⌋+1. Las restricciones dejan w=ph+O(1) y r≥pi+zh−O(1). En la escala t=i/h, las proporciones a ambos lados del corte son por tanto al menos p+z/t y a lo sumo p−z/(1−t), respectivamente, salvo errores de redondeo. En el límite esto obliga al intervalo indicado.

En el interior, con u=p+z/t y v=p−z/(1−t), se tiene

    G′(t)=C(u)−C(v),      C(q)=−p log₂ q−(1−p) log₂(1−q),
    G″(t)=z²[H″(u)/t³+H″(v)/(1−t)³]<0.

La derivada pasa de +∞ a −∞, de modo que el máximo t₀ es interior y único. Por concavidad estricta de H, 0<F<H(p). En una vecindad fija de t₀, F−G(t) está entre dos múltiplos positivos de (t−t₀)².

En esa vecindad, para cada w permitido, empezar en el primer r que cumple el umbral. Por Stirling, el producto de binomiales es O(2^(hG(t))/h), pues ambos pesos difieren en O(1) de los valores de la fórmula. La razón al aumentar r en uno es

    (i−r)(w−r) / ((r+1)(h−i−w+r+1)).

Es decreciente y está uniformemente por debajo de 1 porque u>p>v. La suma en r conserva la cota. En i se tiene una suma de exp(−c(i−ht₀)²/h) con c>0, que es O(√h) agrupando por intervalos de longitud √h. Resulta O(2^(hF)/√h).

Fuera de la vecindad basta la desigualdad binom(n,k)≤2^(nH(k/n)), obtenida con el término k de la expansión de (k/n+1−k/n)^n. Por compacidad todo límite de las proporciones admisibles satisface las restricciones sin redondeo. A t fijo el máximo de la entropía ponderada se obtiene en el menor peso izquierdo permitido, pues H′ es decreciente. Por tanto se pierde una constante positiva en el exponente frente a F. Esto absorbe el número polinómico de índices y los términos de borde. También 2h resulta despreciable.

## Dos bloques para un máximo único

Usar el [sufijo de cobertura uniforme](CAIDA_DIADICA.md), que deja una palabra libre de longitud l=h−O(1) y peso w′=pl+O(1), con w′>pl. Para cada entero i con |i−lt₀|≤√l elegir r=⌈pi+zh⌉+1. Exigir lo siguiente.

- Los prefijos y sufijos no vacíos del primer bloque, de longitud i y peso r, tienen más de p veces su longitud en unos.
- Los del segundo bloque, de longitud l−i y peso w′−r, tienen menos de p veces su longitud en unos.

Las sumas centradas de la palabra completa son no negativas. En la segunda parte se usa el saldo total positivo y el signo de sus sufijos. Su máximo es único y ocurre justo en i por los sufijos del primero y los prefijos del segundo. En particular las palabras de distintos cortes son disjuntas. El multiplicador del primer bloque es al menos 3·2^(λh)>M^λ. A la entrada de ese bloque la órbita supera 12M. El sufijo realiza la primera caída indicada en un aislado distinto por palabra.

### Coste de las dos restricciones de signo

Para longitudes crecientes y proporción de unos en un compacto de (p,1), una fracción positiva uniforme de las palabras de ese peso tiene todos los prefijos y sufijos por encima de la recta. Para probarlo, fijar R unos en cada extremo. Esta condición tiene probabilidad acotada por debajo para R fijo bajo la ley uniforme de las palabras de ese peso. En el centro queda una fracción de ceros q≤1−p−η, para cierto η>0 y longitudes suficientemente grandes.

Para las primeras j posiciones centrales sea Z el número de ceros. Para s>1 se cumple E s^Z≤(1+q(s−1))^j. Al expandir el producto de 1+(s−1)·indicador de cero, la probabilidad de que k posiciones fijadas sean todas cero es a lo sumo q^k por extracción sin reemplazo. Un prefijo que falle requiere Z≥(1−p)(R+j). Su probabilidad queda acotada por

    s^(−(1−p)R) · [(1+q(s−1))/s^(1−p)]^j.

Para s suficientemente próximo a 1 por la derecha el corchete es uniformemente menor que 1. Sumar en j y repetir al revés. Elegir R fijo grande deja probabilidad de fallo total menor que 1/2. Los unos del extremo opuesto solo aumentan el margen. Para proporciones en un compacto de (0,p) se intercambian unos y ceros y se usa 1−p como pendiente.

### Recuento

Las dos proporciones se mantienen en los compactos requeridos. Por Stirling y la estimación cuadrática alrededor del máximo, cada corte aporta al menos un múltiplo positivo de 2^(lF)/l. Hay del orden de √l cortes disjuntos. Esto completa la cota inferior. El paso asintótico, la selección de palabras y el lema de cobertura son pruebas escritas.

## Mayor pico posible

En toda fecha i hasta la caída,

    2^(rᵢ)(Tⁱ(x)+1) ≤ 3^(rᵢ)(x+1).

Lo prueban las dos ramas de T, con igualdad en cada paso impar. Como 3^(rᵢ)<4·2ʰ, queda Pₕ(x)=O(M·(3/2)^(ph))=O(M^(2−p)). Para alcanzar el orden, concentrar al principio de la palabra libre los w′ unos y terminar con ceros. Todos los prefijos respetan la barrera y el multiplicador al terminar los unos es (3/2)^(ph+O(1)). El argumento de cobertura sigue dando la caída requerida y el aislamiento.

## Control finito

    python3 -B control_pico_potencia.py --techos 1 2 7 17 63 128 1024 16384 65535 65536 --anchos 112 128 157 192 256 --bloques 14 --fraccion 3 25

El [control](control_pico_potencia.py) compara cada fila de la doble suma con las paridades reales de dos períodos completos y enumera las primeras caídas. Para M=65536 se observan 165 orígenes con el pico exigido. En las cinco escalas grandes se comprueba la cobertura para el multiplicador concreto y se cuentan palabras de dos bloques por recurrencia. El valor aproximado de t₀ solo elige un subconjunto de cortes. Las comparaciones de alturas y los recuentos son enteros. Las constantes de las cotas finitas aún dejan una distancia grande entre ambas.

La [construcción por primeras marcas](EXCURSION_MARCAS.md) usa los dos extremos del ascenso para imponer un coste alto a cualquier camino a un menor.
