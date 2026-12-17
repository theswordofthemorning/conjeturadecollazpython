# Ratón, Leonas, Cigarras, Vicuñas y Pandas · Qué pesa una vuelta

17 de diciembre de 2026 · C153, B144 y A143 · [Lista](LISTA_TERMINALES.md) · [Salidas](SALIDA_INTERIOR.md) · [Evidencia](evidencia_periodo.txt)

## Reunión a la misma hora

En enteros positivos, T(a) es a/2 si a es par y (3a+1)/2 si es impar. Se sigue tras 1. Sea P(x,k) el número de entradas pares entre las fechas 0 y k−1. Mover (x,i) durante k pasos lleva a (Tᵏx,i+P(x,k)). Dos puntos se reúnen si alcanzan el mismo valor a la misma hora. Pueden haber dado distintos números de pasos.

En la [lista](LISTA_TERMINALES.md) la hoja inicial e da prioridad a R y consume A unidades. Empezar en I(x,i)=(e(x),i+A(x)). Para cada terminal s>1 hay un único índice n con F(s)=36n+27. Se avanza hasta e(dₙ), con dₙ=18n+13, pagando 1+A(dₙ). En 1 se permite esperar una unidad. Se habilitan todas las flechas para esta comparación.

**Dos puntos (x,i) e (y,j) se reúnen por T si y sólo si las listas desde I(x,i) e I(y,j) se reúnen en terminal y hora.**

Al recorrer T desde x hasta b=Tᵏx se alcanza I(b,i+P(x,k)) en la lista, por el encierro de cada fecha. En sentido inverso, cada paso de la lista se realiza por una reunión de T con las horas indicadas. En efecto, la racha inicial de impares de s acaba en 2dₙ sin consumir pares. Se paga uno por dividir y se sigue la ruta preferida desde dₙ.

Para justificar sus costes, R invierte un paso impar. P usa un par y D un impar y un par. En V, desde a y b=⌊a/2⌋ las rachas impares terminan en 3u−1 y u−1, respectivamente, con u≡3 módulo 4. Dos pasos pares desde el primero y un par y un impar desde el segundo se reúnen en (3u−1)/4. La diferencia es uno. La espera en 1 corresponde a 1→2→1. Las reuniones se concatenan prolongando el tramo común desde el origen intermedio. [RelojComun](RelojComun.lean) y [PeriodoTerminal.equivalencia](PeriodoTerminal.lean) prueban ambas direcciones.

## Espectro de vueltas

Para x>0 y todo d≥0 son equivalentes

- existen m,n con Tᵐx=Tⁿx y P(x,m)+d=P(x,n),
- la lista desde I(x,0) alcanza un punto (s,i) del que se alcanza (s,i+d).

Se comparan los dos puntos (x,0) y (x,d). En la lista se traslada en d la ruta del primero al encuentro. La ruta del segundo es prefijo de la trasladada porque el sucesor es único y la hora crece estrictamente. El resto da la vuelta de peso d. La recíproca concatena la vuelta con la ruta de llegada. [PeriodoTerminal.espectro](PeriodoTerminal.lean) incluye d=0.

Por tanto, si hay repetición, **el peso de una vuelta primitiva de la lista es la cantidad de entradas pares de un periodo primitivo de T**. En ambos sistemas deterministas los pesos positivos de retorno son los múltiplos positivos del peso de una vuelta. En T toda vuelta positiva contiene un par, pues en los impares T crece estrictamente. En la lista la espera en 1 representa el periodo trivial. La caracterización por el mínimo positivo es una deducción escrita.

## Primera llegada

Para x>2, x≠4, sea i la hora de primera llegada a 1 en la lista, contando A(x) y sin esperas. Sea E(x) la cantidad de entradas pares **antes de la primera llegada** a 1 por T. Una llegada existe exactamente cuando existe la otra. Cuando existen,

    E(x)=i+2.

Para probarlo asignar saldo 2 al terminal 1 y E(s) a los demás terminales que llegan. Al seguir la bajada inicial de x se tiene E(x)=A(x)+saldo(e(x)). Se prueba por descenso en x. En R el hijo invertido es mayor que 1. D y P consumen un par y V también salvo el borde. Para V con b>2 se usa la reunión anterior, donde u>3 y no se ha pasado por 1 antes de los dos pasos finales. Las prioridades impiden entrar en 2 o 4 desde el dominio considerado. El caso de borde es 3, con E(3)=3, A(3)=1 y e(3)=1. En cada flecha real el saldo baja exactamente su peso, aplicando la fórmula a dₙ≥13. [PrimeraHora.exacta](PrimeraHora.lean) usa la [reducción de llegada](SalidaExacta.lean).

De ahí el criterio de [PlazoUno.exacto](PlazoUno.lean). Para H natural y J=P(x,H)+B(Tᴴx), la hoja 1 se encuentra en S(H,x) si y sólo si T llega a 1 y E(x)≤J+2. Para x=1,2,4 la hoja 1 ya aparece en fecha cero. Los pares (i,E) respectivos son (0,0), (0,1) y (1,2). Por ejemplo en x=27 la hora inicial de llegada de la lista es 27 y el primer plazo que incluye la hoja 1 es H=60. El plazo cuenta pasos de T.

## Cuántos prefijos exigiría un ciclo

Considerar una componente finita con un ciclo dirigido de flechas reales. Se usa la lista de prioridad R. Ningún terminal de ese ciclo llega a 1, pues el saldo o la [cuenta de pares](SALIDA_TERMINAL.md#pasos-pares) decrecería en toda la vuelta. Todos los valores de su componente comparten la no llegada. Por la equivalencia de vueltas, T tiene en esa clase un ciclo no trivial.

Se usa la [cobertura local de Pandas](../revision20261209/PANDAS_ENTRADAS.md#cobertura-y-resultado-global) para entradas menores que V=3·2³¹. No se repitió ese censo. Damos el cálculo para un periodo entero sin suponer que empiece en el mínimo, como contraste con la [ventana del primer cruce](../revision20261210/SITIOS_DE_UNION.md#restricción-racional-del-primer-cruce-sin-descenso).

Sean p y q los números de entradas impares y pares de ese periodo de T. Ambos son positivos. Todas las entradas a son ≥V. Multiplicando cada paso,

    2^(p+q)/3^p = ∏ sobre los impares a de (1+1/(3a)).

Como (3+1/V)^8<2^13 se obtiene q/p<5/8. A lo sumo q impares tienen antecesor par en el ciclo. Los restantes valen al menos 3V/2. Por la media aritmética de los factores, su media geométrica es a lo sumo

    1+(2+q/p)/(9V) < 1+7/(24V).

Se comprueban 2^176251<3^111202 y 2^125743·(24V−7·79335)>3^79335·24V. Para el extremo superior se usa (1+t)^n≤1/(1−nt) cuando t≥0 y nt<1, por (1+t)(1−t)≤1 y Bernoulli. Luego

    176251/111202 < (p+q)/p < 125743/79335.

El determinante es uno. El vector (p+q,p) es suma de múltiplos enteros estrictamente positivos de los dos vectores extremos. Así p≥190537, q≥111457 y p+q≥301994. En particular el ciclo de la lista pesa al menos **111457**.

### Una cota por prefijo

Para toda hoja final z(y) de la ruta preferida final, con y=Tᴴx,

    2^H · 4^J · (z(y)−1) ≤ 3^(H+J) · (x+1).

Cada paso impar multiplica a+1 por 3/2. Para cada paso par se tiene 2·4·(T(a)+1)≤9·(a+1). Para cada bajada pagada a→b al calcular B se tiene 4(b−1)≤3(a−1). En las gratuitas basta b≤a. [CotaReloj.techo](CotaReloj.lean) prueba la desigualdad.

Tomar xₖ=9k+2 e yₖ=81k+20 con 0≤k<L=2^(h+1) y H=⌊6h/5⌋. Si el prefijo toca el ciclo, z(y)≥V y x+1≤81L−60. Sea m el mayor natural que satisface

    2^H · 4^m · (V−1) ≤ 3^(H+m) · (81L−60).

Se tiene J≤m. Cada prefijo que aporta flechas del ciclo las recorre en su lista y puede pagar a lo sumo J−A(x)≤m. Al cubrir las fuentes del ciclo se debe pagar el peso de cada una al menos una vez. Por tanto hacen falta al menos ⌈111457/m⌉ prefijos distintos, aun si se solapan. También se necesitan al menos tantos terminales en el ciclo, pues cada flecha real está cubierta por algún prefijo. Para h≤25 todos los lados están bajo V. Los límites de la tabla se refieren al supuesto de un ciclo en la red, no a cualquier ciclo que pudiera aparecer más adelante en T.

| h | H | m | Mínimo de prefijos |
|---|---:|---:|---:|
| 26 | 31 | 45 | 2477 |
| 27 | 32 | 49 | 2275 |
| 30 | 36 | 62 | 1798 |
| 35 | 42 | 82 | 1360 |
| 40 | 48 | 103 | 1083 |
| 50 | 60 | 144 | 775 |
| 60 | 72 | 185 | 603 |
| 100 | 120 | 349 | 320 |
| 128 | 153 | 463 | 241 |
| 256 | 307 | 988 | 113 |
| 512 | 614 | 2038 | 55 |
| 1024 | 1228 | 4137 | 27 |

[UmbralVuelta](UmbralVuelta.lean) verifica las desigualdades enteras, el paso desde la ventana a p y q, y la tabla con la hipótesis z(y)≥V. El producto, la media geométrica, el uso de la cobertura histórica y la suma sobre un recubrimiento son argumentos escritos. El [control independiente](control_periodo.py) busca la ventana por mediantes y calcula m con fracciones. Para reproducir, compilar los módulos en el orden de la [evidencia](evidencia_periodo.txt) tras las dependencias indicadas y ejecutar el comando Python allí conservado. La tabla no elimina los ciclos que superen esas cotas ni trata una trayectoria divergente.
