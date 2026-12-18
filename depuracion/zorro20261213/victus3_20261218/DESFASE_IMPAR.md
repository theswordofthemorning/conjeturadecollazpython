# Separación de ciclos y fugas en los pesos de primeras visitas

18 de diciembre de 2026 · [Primera visita y mínimo](PRIMERAS.md) · [Controles y piloto](CONTROL_PRIMERAS.md) · [Informe](INFORME.md)

## Qué permite retirar un padre

Se usa S en los impares positivos, como en [Primeras](PRIMERAS.md), con q, f, W, r y U de esa nota. Se admiten todos los relojes naturales, incluido cero. Fijar un padre Pₐ={a+589824t | t≥0}. Una marca a se asigna a una clase completa sólo si su mínimo físico m pertenece a Pₐ. Definir, para d≥1 y z unidad,

    b_d(z) = r_{3d+1}(S^d z),            Z_d = {unidades z ≤ 2·3^(d+1)}.

La lista finita se filtra por b_d(z)∈Pₐ. Formar los tres máximos siguientes, incluyendo cero en cada uno,

    H_d(a) = max U_d(z),
    C_d(a) = max U_d(z) entre los z que vuelven a z en 1 a d pasos,
    D_d(a) = max (U_{d+1}(z)−U_d(z)).

**Los tres límites existen.** El de C es positivo exactamente si hay una clase de esa marca que entra en un ciclo. El de D es positivo exactamente si hay una clase de esa marca que se fuga. El de H es cero exactamente si se retira el padre. Para el piloto la meta es H_d(212383)→0. La lista de restos no cambia al dar este criterio.

El tercer test usa una sola diferencia con signo. Para detectar cualquier fuga se puede suprimir el filtro de padre. Así se obtiene un test global en la ley ternaria con primeras visitas. La cota de U que usa el mínimo es uniforme en d. La convergencia en los tests carece de un plazo efectivo. Se usan (1) de [Primeras](PRIMERAS.md) y el límite escalar en [Weaver, teorema 2](https://rstation.ai/problems/collatz/papers/176), resultados escritos. Al final se precisa qué se comprueba por separado.

## 1. El paso del mínimo local a la marca

Para z fijo, W_d(z) tiene un límite finito por el teorema citado. Por la resta de la última vuelta en (3) de Primeras también existe

    u(z) = lim_d U_d(z) ≥ c/z > 0.

Si x llega a z en j≤d+1 y el mínimo de su clase m satisface S^i x=S^h m con i,h≤d, se tiene

    S^(h+j+d−i) m = S^d z,       0 ≤ h+j+d−i ≤ 3d+1.

Entonces b_d(z)=m. En efecto, todos los candidatos inversos pertenecen a la misma clase. Esto vale para d grande **uniformemente en todas las z que tengan tal visitante x en un conjunto fijo finito**, pues bastan las fechas de encuentro de esos x con sus mínimos. Un x múltiplo de tres está permitido. La cuenta está en [Primeras.traslado y visible](lean/Primeras.lean).

Por la cota superior de Primeras, donde U_d o U_{d+1} exceda ε hay tal x≤B(ε) con j≤d+1. Es suficiente elegir B con C/(B+1)^η≤ε y aplicar la cota a los tramos enteramente >B. El x puede ser un sitio intermedio. Por tanto, al tomar límites de máximos positivos, los sitios estudiados están en las órbitas de un conjunto fijo de orígenes pequeños y la marca calculada es la verdadera. Los que pertenecen a clases con ciclo toman sólo un número finito de valores en esas órbitas.

## 2. Qué ocurre a lo largo de una órbita sin repetición

Sea A una clase sin repetición, m su mínimo, y_i=S^i m. Para cada x∈A, impar, poner k(x)=j−i si S^j x=y_i. Es un entero con signo, independiente del encuentro porque y no repite. Se cumple k(Sx)=k(x)−1. Sea f∞(x)=lim f_d(x) en esa clase. La cota de empaquetamiento usada en Primeras da f∞(x)≥c₁>0 y f∞(y_i)→1. Definir

    A(k) = Σ_{x impar de A, k(x)=k} f∞(x)/x,     k entero.

Es el peso del desfase k. El factor f∞(x)/x es el recíproco de la [estatura](PERMANENCIA.md#límite-para-la-fase-3) del sitio. Para i+k≥0,

    f∞(y_i) U_{i+k}(y_i)
        = Σ_{S^(i+k) x=y_i} f∞(x)/x  ↑ A(k) al crecer i.             (1)

En y_i toda visita es primera. Las listas de la derecha aumentan porque se agrega un paso a ambas trayectorias. La unión es la capa k entera. El miembro izquierdo está acotado por Primeras, de modo que cada suma converge.

**La convergencia es uniforme en k con i+k≥0.** Fijar B. Para cada impar v≤B de la clase, elegir una primera reunión con y en el sitio y_{i(v)}. Tomar i mayor que todos esos índices. Una contribución en (1) a fecha l>i, ausente a fecha i, procede de un x cuyo camino hasta y_l nunca toca un v≤B. Si lo toca, el futuro de v alcanza y_{i(v)} y pasa por y_i antes de y_l, pues esas fechas son únicas. El paso por y_i tendría que ocurrir en i+k. Esto contradice la ausencia. Por la cota para sublistas de Primeras, la diferencia entre las dos sumas es ≤ C/(B+1)^η, independientemente de l y k. Pasar a l→∞ y después a B→∞. Al retirar el factor f∞(y_i) queda

    sup_{k≥−i} |U_{i+k}(y_i)−A(k)| → 0.                              (2)

Por otro lado A(k)→0 al tender k a menos infinito. Si k es menor que todos los k(v) de los v≤B de la clase, una trayectoria de esa capa no puede tocarlos, pues el desfase sólo decrece. Se usa de nuevo el mismo control. Y A(0)≥f∞(m)/m>0. Por tanto existe un k con **A(k+1)>A(k)**.

Al tender k a más infinito A(k) tiene límite. En efecto, para i grande fijo la expresión de (2) por dentro aproxima A(k) uniformemente y U_{i+k}(y_i) tiende a u(y_i). Se obtiene lim_{k→∞} A(k) = lim_{i→∞} u(y_i). No es preciso intercambiar una suma infinita de series de signos distintos.

## 3. Valores exactos de los tres límites

Tomar los siguientes supremos incluyendo el cero, sobre clases de marca a. Para A(k) sólo se consideran las clases A sin repetición.

    H = sup {u(z) para todas las unidades de esas clases, A(k) para todo k},
    C = sup {u(z) para todas sus unidades periódicas},
    D = sup {A(k+1)−A(k) para todo k}.

Cada z fija aparece a partir de cierto corte con su marca exacta. Para k fijo, z=y_{d−k} también aparece para d suficientemente grande. La cota Sx+1≤(3/2)(x+1) da el corte de tamaño y z es unidad desde el primer paso. Si k es negativo y −k>1, el paso 1 de la prueba con j≤d+1 no se aplica a m. Aun así m llega a S^d z en 2d−k≤3d+1 para d grande. Así b_d(z)=m. La convergencia escalar y (2) dan las cotas inferiores de los tres límites.

Para la superior elegir una subsucesión con máximos separados de cero. Por el paso 1 cabe fijar x al pasar a una subsucesión y su marca es la verdadera. Si los z elegidos permanecen acotados, cabe fijar z, y la diferencia tiende a cero. En otro caso se puede exigir z→∞. Entonces x está en una clase sin repetición y z=y_i con i→∞, pues x alcanza esa cola común en una fecha fija. Para H y D aplicar (2) con k=d−i y, para el segundo término, k+1. Aunque k varíe, el error tiende a cero. Para C este caso no es posible. Se concluye que H_d→H, C_d→C y D_d→D.

Una clase periódica tiene al menos una unidad en su ciclo. Toda clase sin repetición tiene la subida estricta exhibida en el paso 2. Cualquier clase contiene alguna unidad. Estas observaciones demuestran las tres caracterizaciones por positividad.

## 4. Una variante sobre el origen y una cancelación necesaria

Para medir sólo el padre, con z=S n y n∈Pₐ, se puede exigir la igualdad más fuerte b_d(z)=n. El origen n ya es candidato al cabo de d+1 pasos y todos los que llegan a z en d también lo son. En las posiciones aceptadas r_d(z)≥n y por tanto U_d(z)≤C/n^η. En cualquier corte n≤L(d) con L(d)→∞, el máximo de U_d(S n) en esas posiciones converge a

    sup {u(S m) | m mínimo físico de clase, m∈Pₐ},

con cero si el conjunto está vacío. La cola de orígenes n>B queda acotada uniformemente y en cada lista finita la condición acaba reconociendo exactamente a los mínimos. La igualdad b_d(S n)=n es monótona en el sentido de que, una vez perdida, no vuelve. Un testigo más pequeño se conserva adelantando un paso los dos relojes. Esta es la variante medida en los [diez padres](CONTROL_PRIMERAS.md).

En las unidades z sin retorno hasta d+1 hay además una fórmula para la diferencia. Sea χ(x)=1 si x≡2 mod 3, −1 si x≡0 mod 3 y 0 si x≡1 mod 3. Por (2) de Primeras y W₁=1+χ,

    U_{d+1}(z)−U_d(z) = Σ_{S^d x=z} χ(x) f_d(x)/x.                   (3)

En particular A(k+1)−A(k) es la suma de χ(x) f∞(x)/x en la capa k, por convergencia absoluta y (1). La presencia de una fuga exige una capa con exceso positivo del resto 2 sobre los múltiplos de tres en **ese peso**, además de A(k)→0 por la izquierda. La equidistribución en progresiones de la clase completa no da esa cancelación por capa. Para cerrar por esta vía queda probar D=0 y excluir ciclos de la marca. El resultado separa las dos tareas y no presupone una respuesta.
