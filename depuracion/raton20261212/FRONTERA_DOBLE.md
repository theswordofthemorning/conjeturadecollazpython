# Cuándo el único representante posible vale exactamente 2x+1

[Familia de tres unos](TRES_UNOS.md) · [Cotejo](cotejar_tres_unos.py) · [Salida](evidencia_tres_unos.txt) · [Empalme formal](LimitesTres.lean)

Usamos el atajo T sobre positivos, T(n)=n/2 para el par y (3n+1)/2 para el impar. Sean B los m≡7 mod 8. Cada entero x tiene dos presupuestos, H para sus pasos y D para los de un posible visitante m. Una reunión puede tener tiempo cero en cualquiera de los dos caminos.

**Resultado.** Fijados H≥4 y D≥5, existen infinitas unidades positivas x módulo tres para las que

    m en B,   m ≤ 2x+1,   Tⁱ(x)=Tʲ(m),   0≤i≤H,   0≤j≤D
    implican   m=2x+1   y   j=i+1.

Hay al menos una reunión de ese tipo. El argumento adapta la comparación de referencias de [Vicuñas para 3 mod 24](../revision20261210/OPTIMO_DE_LA_PROGRESION.md). Aquí se usan seis vueltas del fantasma −5 antes de pasar al fantasma −1. La única búsqueda finita no depende de H ni de D.

El [inventario de doce](SALIDA_DOCE.md) extiende esta ventana a todos los visitantes bajo el techo y localiza las primeras visitas de menores tras una imitación prescrita.

## Construir x

Tomar R=max(0,H−18) y elegir cualquier entero u que satisfaga

    u ≥ 2²¹,       3^(D+6) | u,       1594319 + 9⁶ u ≡ 0 mod 2ᴿ.

El teorema chino del resto da una progresión infinita. Poner

    x₀ = 786427 = 3·8⁶−5,       z = 1594318 = 3·9⁶−5,
    x = x₀ + 8⁶ u,              y = z + 9⁶ u.

Se tiene x≡1 mod 3 y x≡11 mod 16. El bloque impar, impar, par envía 8w−5 a 9w−5. Sus seis repeticiones dan T¹⁸(x)=y. A partir de y se pueden dar al menos R pasos impares porque 2ᴿ divide y+1. Además y>2x+1 y y≡1 mod 3.

Escribiendo x=16k+11, el [enlace explícito](LimitesTres.lean) es

    T⁴(x) = 27k+20 = T⁵(2x+1).

## Separar las dos partes de cualquier camino visitante

Supongamos que hay una reunión como la del enunciado. Avanzar ambos caminos otros L=max(0,18−i) pasos. Queda

    Tʰ(m)=Tʳ(y),       h=j+L≤D+18,       r=i+L−18≤R.

Como T(v)+1≤3(v+1)/2 para todo v positivo, y los r pasos desde y son impares, h<r exigiría m>y. También h=r exigiría m≥y. Por tanto h>r. Poner t=h−r y a=Tᵗ(m).

En los últimos r pasos del visitante sea v el número de entradas pares. Invertimos esa misma palabra desde −1, con las operaciones w↦2w y w↦(2w−1)/3. Se llega a un entero negativo −d y se obtiene

    1 ≤ d ≤ 2ᵛ,        a = 3ᵛ(y+1)−d.

En detalle, los dos destinos Tʳ(y) y −1 difieren en 3ʳ(y+1)/2ʳ. Las inversiones son enteras por inducción, pues la diferencia dispone de un factor tres para cada inversión impar pendiente. Cada duplicación duplica la magnitud negativa, cada inversión impar legal la conserva o reduce. Al cabo de las r inversiones la diferencia es 3ᵛ(y+1). El caso r=0 da d=1.

**Se necesitan t≥3 pasos al principio.** Si v≥1, entonces a≥3y+1, por la cota de d y el crecimiento de 3ᵛ(y+1)−2ᵛ. En dos pasos o menos desde m<y se tendría a+1≤9(y+1)/4, insuficiente. Si v=0, se tiene a=y. El último padre de y tiene que ser 2y porque y≡1 mod 3. En uno o dos pasos llegar a y desde m<y exigiría alcanzar 2y en a lo sumo uno, también imposible.

## Una comprobación independiente de ambos presupuestos

Sea s el número de entradas impares en los primeros t pasos desde m. Definir

    b = 3ᵛ(z+1)−d,          a₀ = m − 2ᵗ·3ᵛ·9⁶ u / 3ˢ.

El cociente que multiplica a 2ᵗ es entero, ya que s≤D+18 y 3^(D+18) divide 9⁶u. El primer tramo de a₀ copia las t paridades de m y acaba en b. Para verificarlo se prolonga temporalmente T a los enteros con la misma fórmula. La diferencia inicial es múltiplo de 2ᵗ y en t pasos se convierte en 3ᵛ·9⁶ u. Como b≥z>0 y los no positivos permanecen no positivos, a₀ es positivo. Además a₀≡7 mod 8 por t≥3.

El término aditivo en Tᵗ(a₀) es no negativo, por lo que 3ˢa₀≤2ᵗb. Usando b<3ᵛ(z+1) obtenemos

    a₀ < (m−a₀)(z+1)/(9⁶u)
       ≤ (2x+1)(z+1)/(9⁶u) < 1572863.

La última función de u es decreciente, y en u=2²¹ la desigualdad resulta por multiplicación cruzada. Así el mayor a₀ admisible es 1572855. Para b basta exigir cualquiera de los intervalos

    (z+1)3ᵛ−2ᵛ ≤ b < (z+1)3ᵛ,     v≥0.

Se permiten todos los d de esos intervalos aunque algunos no procedan de una palabra firmada. La ampliación es deliberada y favorece al posible visitante.

**Comprobación finita.** Para los 196607 enteros 7,15,…,1572855 se siguió T hasta 1. La continuación 1,2,1 nunca visita los intervalos. Sólo se encontró una entrada en ellos,

    a₀ = 1572855,     t = 19,     s = 12,     v = 0,     b = z.

La primera implementación comparte los recorridos ya verificados y examina 1408828 sitios. La segunda vuelve a recorrer cada trayectoria sin esa memoria y usa búsqueda binaria en los intervalos precalculados hasta el máximo, verificando también ese techo. El mayor plazo a 1 fue 333. Un tope insuficiente aborta el cálculo. Véase la [salida reproducible](evidencia_tres_unos.txt). La caja tiene exactamente los extremos que exige la prueba, independientemente del tamaño de x.

Al sustituir queda m=1572855+2¹⁹u=2x+1. Y 19=t=h−r=j−i+18 da j=i+1. Esto prueba también que los relojes iguales pierden todas las reuniones bajo el techo en esas ventanas.

## Qué implica para la copa original

Sean P(k)=27k+20 y dos plazos arbitrarios A,C≥0. Aplicar el resultado con H=A+4 y D=C+5. En cada x de la progresión obtenida, k=(x−11)/16 y

    16k+11 → en cuatro pasos → P(k) ← en cinco pasos ← 32k+23.

El primero es menor que P(k). El último es 2x+1. Si Tⁱ(P(k))=Tʲ(P(l)) para algún l<k, i≤A y j≤C, tendríamos T^(4+i)(x)=T^(5+j)(32l+23) con un visitante de B estrictamente menor que 2x+1. Es imposible. [Lean](LimitesTres.lean) prueba la transferencia bajo la hipótesis de unicidad. La construcción y la unicidad tienen prueba escrita con el cálculo anterior.

**Por tanto, para cada par de plazos fijos hay infinitos miembros de P con un visitante menor externo en cuatro pasos y sin ningún visitante menor de P dentro de ambos plazos.** La afirmación incluye al padre por índice y a todos sus reemplazos menores en P. No excluye reuniones más tardías. Tampoco afirma que un mismo entero resista al variar los plazos.

En B ocurre algo parecido. Fijados A,C, tomar H=A+4 y D=C+5. Desde n=2x+1 una reunión en i≤A con un m menor de B en j≤C se podría prolongar en ambos lados hasta que el reloj de n fuera al menos cinco. Desde x se llegaría entonces al mismo sitio en un paso menos, contradiciendo la unicidad. Sin embargo x<n se encuentra con n a los cuatro y cinco pasos. De aquí sale la sustitución de toda la clase 23 mod 32 por su origen de la [base mixta](TRES_UNOS.md#la-condición-sobre-el-tres-y-el-cambio-de-base).

La obstrucción se puede mantener al crecer los plazos. El primer u admisible es menor que 2²¹+2ᴿ·3^(D+6). Para A=C=L, los ejemplos de P se pueden elegir de tamaño O(6ᴸ), y crecen al menos como una constante por 3ᴸ. En esa sucesión el máximo de los dos relojes de cualquier reunión interna con un menor excede L≥log₆ P(k)−O(1). Esto no da una cota superior para encontrar la reunión.
