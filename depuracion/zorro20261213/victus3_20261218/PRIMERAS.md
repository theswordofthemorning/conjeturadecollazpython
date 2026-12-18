# Peso de las primeras visitas y mínimo alcanzable

18 de diciembre de 2026 · [Aplicación a cada padre](DESFASE_IMPAR.md) · [Controles](CONTROL_PRIMERAS.md) · [Fase 3](../../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md)

## El reloj y las dos cantidades

En los impares positivos, g(x)=v₂(3x+1) y S(x)=(3x+1)/2^g(x), incluso si x=1. Una unidad es aquí un impar no divisible por tres. La clase de reunión es la misma que para T con relojes independientes, pues cada positivo alcanza un impar y se conservan todos los impares sucesivos. El mínimo físico de una clase es impar. En este texto d cuenta **pasos de S**, es decir, entradas impares de T, y puede ser cero.

Para una unidad positiva z y d≥0 definimos

    r_d(z) = min {x impar positivo | S^i x=z para algún 0≤i≤d},
    q(x) = 3x/(3x+1),    f_d(x) = ∏_{0≤i<d} q(S^i x),
    U_d(z) = Σ f_d(x)/x,  sobre x con primera visita a z exactamente en d.

El mínimo admite al propio z, y se toman todos los orígenes impares, incluidos los múltiplos de tres. Para todo η fijo con

    0 < η < 1−H₂(log₃2)+1/351

hay constantes c,C positivas tales que, simultáneamente en z y d,

    c/r_d(z)  ≤  U_d(z)  ≤  C/r_d(z)^η.                             (1)

En particular sirve η=1−H₂(log₃2)+7/2500. Para la cota derecha basta sumar **un subconjunto cualquiera** de primeras visitas cuyos tramos, origen y llegada incluidos, estén por encima de B. Su contribución es ≤ C/(B+1)^η aunque r_d(z) sea pequeño. Esto permitirá comparar varios relojes sin suponer densidad uniforme sobre mínimos móviles.

La prueba es escrita, usa leyes externas de primera entrada y un piso para la ley de Syracuse. Las constantes no son numéricas. [Primeras.lean](lean/Primeras.lean) comprueba las separaciones finitas de órbitas, el cambio de fecha y la corrección en los ciclos.

## El cálculo con trits

Con d brechas G independientes, P(G=j)=2^(−j) para j≥1, sea W_d(z) igual a 3^d veces la probabilidad de obtener z módulo 3^d al formar

    Σ_{i=1}^d 3^(i−1) 2^(−G₁−⋯−Gᵢ).

Así W₀=1. Invertir una palabra desde un impar positivo z exige esa congruencia y basta con ella. En efecto, la primera cifra exige que (2^G₁ z−1)/3 sea integral. Este cociente es impar positivo y las cifras siguientes exigen la condición para las brechas restantes. El orden inverso fija las valoraciones exactas. De la multiplicación de los factores q se obtiene

    W_d(z)/z = Σ_{S^d x=z} f_d(x)/x,                               (2)
    W_d(z) = Σ_{g≥1, 2^g z≡1 mod 3} 3·2^(−g) W_{d−1}((2^g z−1)/3).

La primera fórmula es la identidad de flujo de [Weaver, §2](https://rstation.ai/problems/collatz/papers/176). Las dos series convergen. Si p es el menor entero positivo con S^p z=z, se usa

    U_d(z) = W_d(z)/z − 1_{p≤d} f_p(z) W_{d−p}(z)/z.              (3)

Sin tal p el segundo término vale cero. Basta buscar retornos hasta d. En efecto, la visita final deja de ser primera precisamente si había visita en d−p. Se quita sólo la **última** vuelta aunque haya varias. La identidad (3) incluye U₀(z)=1/z.

## Por qué vale la cota superior aun en un ciclo

Se usan dos resultados de primera entrada en el mapa S. Para los impares en (X/4,X] se escribe Pass_b(x) para el primer impar de la trayectoria que no supera b, incluyendo x, con valor ∞ si no existe.

* El [teorema 14 de entradas uniformes](https://rstation.ai/problems/collatz/papers/12) da al menos cX/v fuentes de Pass_v=v para toda unidad v y todo X≥C₀v.
* El [teorema 1 de la cota por potencias](https://rstation.ai/problems/collatz/papers/102) da a cada valor de Pass_B, incluido ∞, probabilidad ≤ C B^(−η) para B≥2 y X≥4B.

La idea de cargar muchos caminos a una sola primera entrada figura también en la proposición 6 del segundo trabajo. Aquí el impedimento es que los orígenes del tramo observado pueden tener antecesores pequeños fuera del tramo. Por eso se condiciona **cada origen por su propia primera entrada**, antes de agregar.

Tomar una lista finita de fuentes x con primera visita a z en d y todo su tramo >B. Para d=0 la suma se acota directamente. Para d>0 sustituir un x no unidad por v=4x+1 y dejar v=x para las unidades. S(v)=S(x) porque 3(4x+1)+1=4(3x+1). Si v=z en la sustitución, su visita inicial ya no es primera. Se trata junto con los demás v de la órbita de z. Cada v tiene multiplicidad a lo sumo dos y v≤5x.

Entre los v de la órbita de z hay como máximo **un valor distinto**. En efecto, si v=S^a z y w=S^b z vuelven ambos a z en d pasos, S^(a+d+b) z es tanto v como w. Su coste total de recíprocos es ≤10/(B+1).

Los demás v son incomparables. Si S^i v=w con i>0 e i≤d, w visitaría z antes de d. Si i>d, w estaría en la órbita de z. Por tanto ninguna trayectoria puede pasar por dos v distintos de esta segunda lista. Tomar X tan grande que valgan simultáneamente los dos resultados citados para todos los v. Los sucesos Pass_v=v son disjuntos y todos implican Pass_B=Pass_B(z). Hasta v los sitios anteriores superan v, y desde v hasta z todos superan B. La implicación incluye la ausencia de entrada. Resulta

    cX Σ_v 1/v  ≤ C X B^(−η).

Se vuelve a las x con coste ≤10, se usa f_d≤1 y se pasa al supremo sobre sublistas finitas. Los pisos B=0,1 se cubren por el mismo argumento con probabilidad máxima uno. Para (1) poner B=r_d(z)−1, pues un valor menor en cualquier tramo sería también un origen admisible.

## Por qué se conserva el piso inferior

Usamos dos cotas uniformes.

1. W_k(v)≥c₀ para toda unidad y todo k. Se deduce del [teorema 2 sobre átomos conjuntos](https://rstation.ai/problems/collatz/papers/10), sumando en una banda central del total de brechas de anchura proporcional a √k. Los k pequeños presentan sólo un número finito de restos, todos realizables porque se pueden elegir sucesores inversos que son unidades.
2. En cualquier tramo sin repetición f_j≥c₁. Basta acotar la suma de 1/x en los estados del tramo. La [cuenta de Perdices](../../perdices20261007/MINIMOS.md#2-sumar-desde-el-piso-sin-perder-el-resto) lo hace para una trayectoria de T sin repetición. Para un tramo finito de S con impares distintos se utiliza la misma cuenta de colisiones en el segmento de T que acaba en su último impar. Si hay repetición par en ese segmento habría repetición del siguiente impar. También se puede usar la cota de empaquetamiento indicada en [Weaver, §1](https://rstation.ai/problems/collatz/papers/176).

Sea m=r_d(z) y j la primera visita desde m. Si m es múltiplo de tres, j≥1 y se parte de u=S(m), unidad ≤2m, reduciendo j en uno. En otro caso u=m. El tramo desde u hasta z, de longitud l≤d, no repite estados. Si l=d basta su término en U_d.

Si l<d, elegir un antecesor v=(2^g u−1)/3 unidad con 1≤g≤6 **fuera de la órbita de z**. Hay dos opciones unidades, ya que las seis potencias recorren las unidades módulo nueve. A lo sumo una puede estar en la órbita de z por la unicidad recién probada a fecha l+1. Así v≤22u. Toda visita a v en k=d−l−1 pasos llega por primera vez a z en d. Un encuentro anterior con z pondría a v en su órbita o contradiría la primera visita desde u. Por (2), la suma de esas contribuciones es

    W_k(v)/v · f_{l+1}(v) ≥ c₀ c₁/v ≥ c₀ c₁/(44m).

Esta parte es la que permite seguir usando el reloj entero en presencia de ciclos. Concluir que U_d se hace pequeño exige información sobre el mínimo o sobre cancelaciones. (1) por sí sola no descarta ningún mínimo.
