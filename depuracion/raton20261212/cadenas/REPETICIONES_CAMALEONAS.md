# Camaleonas · Cuánto se puede reutilizar de cada palabra

[Ratón](../RATON.md) · [Camaleonas](../CAMALEONAS.md) · [Huecos](HUECOS_CAMALEONAS.md)

**Resultado elemental.** Para anotar las paridades de cada tramo copiamos su primer período. Si los símbolos posteriores al primer período de cada tramo suman un peso R y se usaron m tramos abiertos, entonces

    R² ≤ 2 m E,        E = ∑_{0≤t<n} ⌊log₂ x_t⌋ / (B+t)².           (1)

El factor 2 es óptimo. La desigualdad vale para cualquier entero B≥1, sin ninguna hipótesis de crecimiento. [Lean](AhorroCuadratico.lean) verifica (1) sin premisas externas. Una órbita inyectiva que ahorre una fracción positiva del peso con a lo sumo una cantidad logarítmica de tramos tendría que crecer exponencialmente en una subsucesión. Más abajo se cuantifica el exceso de impares que exigiría.

**Resultado con Schlickewei.** Cuando se usan pocos tramos, el límite inferior de la fracción de peso en aquellos cuyo período h es grande en relación con su posición alcanza al menos log₃ 2 al crecer el peso total. Los períodos pueden elegirse de nuevo en cada tramo. La estimación [PrecioFijo](HUECOS_CAMALEONAS.md#el-enunciado-local) está demostrada por escrito y es premisa en Lean. Para la aplicación a ciclos se añade Rhin.

## Qué se cuenta

Para x entero positivo, x₀=x y x_{t+1}=T(x_t), con T(y)=y/2 para y par y (3y+1)/2 para y impar. El reloj sigue después de 1. Se registran n entradas de paridad en [0,n). Cada una pesa w_t=1/(B+t). El peso de un intervalo de longitud l que empieza en a es

    W(B+a,l) = ∑_{0≤j<l} 1/(B+a+j).
    W = W(B,n),       0 ≤ W − ln(1+n/B) ≤ 1/B.

La última cota sale por comparación con la integral. No hay ley aleatoria.

Se parte [0,n) en m intervalos no vacíos disjuntos. Una pieza (a,l,h) tiene 1≤h≤l y cumple x_t≡x_{t+h} módulo 2 para a≤t<a+l−h. No se exige que h sea mínimo ni que divida l. Con h=l se anota todo. Si h<l exigimos x_a≠x_{a+h}. Llamamos **abierta** a una partición que cumple esta condición. Es automática si los n valores son distintos. Excluir el retorno importa, pues una vuelta real se puede copiar sin límite.

En la pieza se anotan los primeros h símbolos y se reutilizan los r=l−h siguientes. El peso reutilizado es Rᵢ=W(B+a+h,r). Por aditividad,

    R = ∑ Rᵢ = W − ∑ W(B+a,h).

Se mide sólo el peso de los símbolos. Describir los extremos y los períodos también requeriría información. Para el 27, n=70 y B=5, el [máximo exacto de R/W](evidencia_repeticiones.txt) es 0,538302229… y hay un óptimo con 21 piezas. El [mínimo de 17](../CAMALEONAS.md) se refiere a cubrir con las quince fases de los tres fantasmas, otro criterio.

## El coste elemental y su constante

Con r>0 se restan dos órbitas durante sus r paridades comunes. Si hay q impares, la diferencia final es 3^q veces la inicial dividida por 2^r. Así 2^r divide x_{a+h}−x_a, que es distinto de cero. Para u igual al índice del mayor de esos dos valores, x_u≥2^r. Como T(y)≥y/2, queda

    ⌊log₂ x_{u+j}⌋ ≥ r−j         (0≤j<r).                         (2)

Los r sitios desde u caben en la pieza incluso si u=a+h. Para cualquier sucesión de pesos no negativos y no crecientes w_t, escribamos f_j=w_{a+h+j}. Como u≤a+h,

    (∑ f_j)² + ∑ f_j²
        = 2 ∑_{0≤j≤k<r} f_j f_k
        ≤ 2 ∑_{0≤j<r} (r−j) f_j²
        ≤ 2 ∑_{a≤t<a+l} ⌊log₂ x_t⌋ w_t².                          (3)

También vale con r=0. Sumamos sobre piezas disjuntas y aplicamos Cauchy, R²≤m∑ Rᵢ². Con pesos armónicos da (1). Con peso uno da, para U=n−∑h,

    U² + m U ≤ 2m ∑_{0≤t<n} ⌊log₂ x_t⌋.

Para la optimalidad tomamos x=2^n, n≥2, B=n² y una pieza de período uno. Sus n entradas son pares y x₀≠x₁. Se tiene R≥(n−1)/(B+n−1) y E≤n(n+1)/(2B²). Por tanto

    2 ≥ R²/E ≥ 2(n−1)² B² / (n(n+1)(B+n−1)²) → 2.

Aquí se permite dar a B cualquier valor positivo. Queda aparte la pregunta de la mejor constante imponiendo B mínimo.

## Qué exigiría a una órbita inyectiva

Con x y B fijos, llamemos P(t) al número de impares antes de t. En una trayectoria inyectiva x_t→∞. La identidad multiplicativa exacta es

    log₂ x_t = log₂ x − t + (log₂ 3) P(t)
               + ∑_{j<t, x_j impar} log₂(1+1/(3x_j)).

La última suma es o(t) por Cesàro. El cociente E/W es la media con pesos w_t de ⌊log₂ x_t⌋/(B+t). Si en una subsucesión n→∞ tenemos m≤M W con M>0 y R≥ρ W con ρ>0, (1) exige E/W≥ρ²/(2M). El límite superior de una media de pesos positivos con W→∞ no supera al de los términos. Así

    limsup_{t→∞} P(t)/t ≥ (log₃ 2) (1 + ρ²/(2M)).                  (4)

En particular, si log₂ x_t=o(t), toda sucesión de particiones abiertas con m=O(W) cumple R=o(W). Esta conclusión vale aunque la segunda copia sólo empiece. La hipótesis de crecimiento subexponencial en una eventual órbita divergente sigue abierta aquí.

Hay una versión por sitios que no promedia las alturas. Sea A_s la suma de w_t sobre los t<n con 2^(B+t)<(x_t+1)^s. Para enteros d,K≥1,

    (1−1/d) R ≤ m/K + A_{d(K+1)}.                                (5)

Si Kr≤B+a+h, la pieza aporta Rᵢ≤1/K. Si Kr>B+a+h, para j<r−⌊r/d⌋ se cumplen B+u+j<(K+1)r y d(r−j)≥r. Por (2) esos sitios desde u están en A. Pesan al menos (1−1/d)Rᵢ porque se omite a lo sumo el último 1/d de los sitios y u≤a+h. Sumando se obtiene (5). Si m≤M W y R≥ρ W, con d=2 y K≥4M/ρ se fuerza A_{2(K+1)}≥ρ W/4.

## Períodos elegidos localmente

Desde aquí suponemos 0<x<2^B. Sea λ=log₃ 2, β=log₂ 3−1. Para cada M≥0 y 0<η≤1 existen enteros K≥1 y A tales que toda partición abierta con m≤M W y W≥A cumple

    ∑_{K h>B+a} W(B+a,l) ≥ (λ−η) W.                              (6)

Se cuenta la pieza **completa**. Se pueden tener piezas con h=l. La condición de la suma compara el período con el tiempo ya transcurrido y los bits iniciales. Para cada pieza se tiene

    l < B+a+2h.                                                   (7)

En efecto, si r>0, 2^r divide una diferencia no nula entre valores menores que 2^(B+a+h), por T(y)≤2y para y≥1. Si r=0 es inmediato. Así todas las piezas contadas en (6) tienen l/h<K+2. En ellas los primeros h símbolos pesan al menos 1/(K+2) del total de la pieza, por monotonía de los pesos. En particular, con m≤M W, la fracción (W−R)/W queda separada de cero aunque haya crecimiento exponencial.

### Demostración de la proporción

Usamos [PrecioFijo](HUECOS_CAMALEONAS.md#el-enunciado-local), cuya prueba escrita emplea el [teorema 2.3 de Schlickewei en la exposición de Bilu](https://arxiv.org/pdf/0907.2098#page=4). Fijamos 0<ε≤1. Elegimos un entero s≥1 con 2M≤εs, tomamos C de PrecioFijo para s cortes y ese ε, y finalmente K≥1 con máx(C,M)≤εK.

En cada pieza con Kh≤B+a etiquetamos los primeros l−h sitios con h. El resto de las etiquetas son cero, incluida la posición n. Hay a lo sumo 2m cambios. Cuando c(t)>0, x_t y x_{t+c(t)} comparten paridad y siguen distintos, pues al restar cada paso coincidente se multiplica la diferencia por 1/2 o 3/2. Además Kc(t)≤B+t. Sea f(t)=1 si c(t)>0 y f(t)=−β(x_t mod 2) si c(t)=0.

En cualquier grupo que comienza en u y en cada prefijo de longitud v del grupo con a lo sumo s cambios tomamos b=B+u. En ese prefijo las etiquetas están acotadas por H=⌊(b+v)/K⌋. Si H=0, f≤0. En otro caso, como x_u<2^b, PrecioFijo da

    ∑ f ≤ b+εv+CH ≤ (1+ε)b+2εv.

Así los prefijos de (f−2ε)/2 suman a lo sumo b. Por [sumación parcial](SumaArmonica.lean), la suma ponderada de esa función en el grupo es a lo sumo uno. Partimos después de cada s cambios, contando el cambio final en el grupo de la izquierda. Bastan 1+2m/s≤1+εW grupos. Sumando se obtiene

    (1−4ε)W ≤ ∑_{t<n} w_t(1−f(t))+2.

Cada etiqueta cero cuesta a lo sumo 1+β≤2. En las piezas con Kh≤B+a sólo se omitieron los últimos h sitios, de peso a lo sumo h/(B+a)≤1/K por pieza. Este extremo es distinto de los primeros h símbolos que se anotan al calcular R. El total omitido en esas piezas pesa a lo sumo m/K≤εW. Luego

    (1−6ε)W ≤ (1+β) ∑_{K h>B+a} W(B+a,l) + 2.                    (8)

Con ε=η/12 y W≥4/η basta multiplicar por λ=1/(1+β) para obtener (6).

### Sin fijar el período máximo al empezar

Para todo M≥0 existe D_M tal que, para toda partición abierta con h≤H en cada pieza,

    M W(B+H,n) ≤ m + D_M.                                        (9)

En (8) elegimos ε=1/12 y cambiamos B por B'=B+H+KH, válido porque x<2^B. Ninguna pieza entra en la suma. Si m≤M W(B',n), se sigue W(B',n)≤4. En caso contrario ya se tiene M W(B',n)<m. Se concluye con W(B+H,n)−W(B',n)≤KH/(B+H)≤K y D_M=M(K+4). Por el mismo argumento, usando (7) en vez del cambio de B, si todas las piezas cumplen l≥(K+2)h entonces M W(B,n)≤m+4M.

En particular, cuando n/(B+H)→∞ se cumple m/ln(n/(B+H))→∞. Para B fijo y m=O(ln n), el período máximo satisface ln H/ln n→1 tomando H=máx h. En efecto, cualquier subsucesión con H≤n^(1−δ) para δ>0 contradiría (9) con M suficientemente grande. Lo mismo ocurre en **cada prefijo** de longitud t≥n^γ con γ>0 fijo. Al cortar una pieza por el final se usa mín(h,longitud restante), y m=O(ln t) uniformemente. Esto impide concentrar todos los períodos grandes al final.

### Cuándo se necesitan alturas grandes dentro de la pieza

La estimación más precisa para l>h usa 2^h(x_{a+h}+1)≤3^h(x_a+1), por inducción sobre h. Multiplicando la desigualdad estricta 2^(l−h)<máx(x_a+1,x_{a+h}+1) por 2^h se obtiene

    2^l < 3^h(x_a+1).                                            (10)

Para dos copias completas se exige x_a+1>(4/3)^h. En general, para enteros d,e positivos con 2·3^d≤2^e y e h≤d l, (10) implica 2^h<(x_a+1)^d. En una pieza de (6), si además 2dj<h, entonces

    2^(B+a+j) < (x_{a+j}+1)^(2d(K+1)).

En efecto x_a+1≤2^j(x_{a+j}+1) y B+a+j<(K+1)h. Por (7) esos primeros ⌈h/(2d)⌉ sitios pesan al menos 1/(2d(K+2)) del peso de la pieza. Por tanto, con los parámetros de (6),

    (λ−η)W ≤ ∑_{d l<e h} W(B+a,l) + 2d(K+2) A_{2d(K+1)}.          (11)

Por ejemplo d=3 y e=6 cubren cualquier pieza de al menos dos copias. (5) mide lo reutilizado, mientras que (11) incluye el primer período.

### Una vuelta cortada en cualquier fase

Consideremos un ciclo positivo que evita 1, de período mínimo n. [Con CotaRhin](../ciclos/OchentaDos.lean), el mínimo y cumple y≤n^15. Pongamos Bₙ=15(⌊log₂ n⌋+1). Se tiene y<2^Bₙ. Para **cualquier** partición desde cualquier fase, con h≤H, vale

    M W(Bₙ+H,n) ≤ m + D_{2M}.                                    (12)

Si el mínimo aparece en i, leemos [i,n) desde y y [0,i) desde x₀=T^(n−i)(y). Cada parte se corta conservando las intersecciones no vacías, con h nuevo igual al menor de h y la longitud retenida. Cada lectura tiene a lo sumo m piezas y es abierta por minimalidad. Aplicamos (9) con multiplicador 2M y anchos Bₙ y Bₙ+n−i respectivamente. Las dos sumas armónicas se concatenan exactamente. Dividiendo por dos queda (12), también con i=0.

Si n/H→∞, entonces m/ln(n/H)→∞. Para H≥Bₙ se pierde a lo sumo ln 2 en el logaritmo. Para H<Bₙ se pierde O(ln ln n) frente a ln(n/H)∼ln n. Así, en una hipotética familia con n→∞ y m=O(ln n), el máximo período H satisface ln H/ln n→1 en cualquier fase. Si además l≥(1+δ)h para un δ>0 fijo en todas las piezas, por (2) el máximo de ⌊log₂ x_t⌋ en la vuelta es al menos δH. La estimación del mínimo no impone una cota semejante por arriba para el máximo.

## Qué está comprobado

- [PalabrasLocales](PalabrasLocales.lean) define las particiones. [AlturaSolape](AlturaSolape.lean), [SolapePesado](SolapePesado.lean), [TrianguloSolape](TrianguloSolape.lean) y [AhorroCuadratico](AhorroCuadratico.lean) verifican la altura (2), el triángulo, (1) y (5). La optimalidad, la extensión a pesos generales y (4) quedan por escrito.
- [RetardoRelativo](RetardoRelativo.lean), [GruposRelativos](GruposRelativos.lean), [EtiquetasLocales](EtiquetasLocales.lean), [PartirMasa](PartirMasa.lean), [ExtremosPartes](ExtremosPartes.lean), [PesoPeriodos](PesoPeriodos.lean) e [InversionPeriodos](InversionPeriodos.lean) prueban la deducción de (6), (8) y (9) desde PrecioFijo. Su [demostración escrita y el tramo pendiente en Lean](HUECOS_CAMALEONAS.md#evidencia-y-alcance) se conservan por separado.
- [AlturaRepetida](AlturaRepetida.lean) y [PrecioAlturas](PrecioAlturas.lean) prueban las cotas locales de altura sin premisas externas. [DilemaAlturas](DilemaAlturas.lean) recibe PrecioFijo para (11). [RecortarLectura](RecortarLectura.lean) verifica la restricción a cualquier subintervalo y [PeriodoVuelta](PeriodoVuelta.lean) prueba (12) desde PrecioFijo y CotaRhin. Los pasos a límites son argumentos escritos.

Desde esta carpeta se reproduce con Mathlib local.

    python3 -I control_repeticiones.py --longitud 9 --origen 27 --pasos 70 --potencias 10
    sh comprobar_repeticiones.sh

El [control independiente](control_repeticiones.py) tomó 2,58 s y 19676 KiB. Se leyeron las 512 palabras distintas desde x=1,…,512. De 37886 elecciones de pieza y período, 220 tenían retorno y 37666 eran abiertas, incluidas 9862 con comparación y final incompleto. Se cotejaron [411051 particiones abiertas y 478412 recortes](evidencia_repeticiones.txt) con enteros tras eliminar denominadores. Para (5) se probaron cuatro parejas (d,K). La optimización para el 27 se hace por programación dinámica, conservando para cada extremo y cantidad de piezas el mayor peso alcanzable. Para n=1024 y B=n² la parte entera de 10⁶ R²/E fue 1993498. Este barrido no estima las constantes de Schlickewei.

La [recompilación desde una carpeta vacía](comprobar_repeticiones.sh) con Lean 4.32.2 y Mathlib local tardó 296,81 s, con 5117000 KiB de máximo residente por proceso. Se compararon los enunciados consultados y las [52 respuestas de axiomas](axiomas_repeticiones.txt) de los 17 módulos, sin `sorryAx`. La revisión de los 17 con `LEAN_NUM_THREADS=1 leanchecker --verbose` tardó 78,50 s y registró 2339004 KiB. Utiliza el mismo núcleo de Lean.

## Siguiente problema

El [balance de alturas](ENTRADAS_CAMALEONAS.md) ya descuenta las fronteras comunes de las piezas y obliga a una frecuencia mínima de impares. Sigue pendiente aprovechar la parte impar de la diferencia inicial entre las dos copias.
