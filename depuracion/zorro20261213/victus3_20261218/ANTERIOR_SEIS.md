# Cuándo coincide la fecha de la fórmula con la primera reunión sin restricciones

18 de diciembre de 2026 · [Serie de progresiones](RACHA_SEIS.md) · [Prueba de imagen pequeña](../../revision20261209/VISITAS_SIN_TOPE.md) · [Rachas sin tope](../RACHAS_SIN_TOPE.md) · [Controles](evidencia/cota6.txt)

## C · Resultado en cada progresión

Sea T(x)=x/2 para x par y (3x+1)/2 para x impar en los positivos, continuando tras 1. Sea J la primera fecha del origen con un visitante positivo menor, a cualquier fecha del visitante. Para h≥45 fijo, tomar l=h−44, k≥0 y

    n=N+A k,   N=1076885558738335,   A=729·2⁴²,
    X=T⁴²n=5601506796893237+3³⁴k,   Z=(X−2)/3,
    z=(3/2)ˡ(Z+1)−1 entero ≡2 mod 4.

La última línea selecciona una sola progresión de k módulo 2^(l+2). La densidad relativa se toma en esa progresión al crecer k. Los siguientes intervalos son uniformes en h.

| Población condicionada | Densidad de J=h |
|---|---:|
| Toda la progresión | entre 95,655 % y 96,517 % |
| Sólo los que quedaban en los filtros de 16 y 30 de [Sufijos](SUFIJOS_SEIS.md) | entre 99,036 % y 99,928 % |

En realidad, el segundo intervalo sigue siendo válido si se añade cualquier condición binaria fija de densidad positiva compatible con la progresión, entre ellas pasar las comparaciones de precios de seis impares totales hasta un horizonte fijo. En J=h el visitante de mínimo reloj es M=(512n−1241)/729, con h+9 pasos y h−10 impares, y es el único que usa el mínimo de impares. Así se obtienen **primeras reuniones con los dos relojes y el coste mínimo de impares creciendo juntos**. La medida es interna a estas progresiones.

## B · Qué se cuenta exactamente

Poner X_l=T^(42+l)n=3z+2. La reunión antes de h equivale a recibir una visita en X_l. Una reunión antes del paso h−2 se prolonga hasta ese sitio. En h−1 el valor X_l/2 es mayor o igual que n y congruente con 1 módulo 3. Su único último paso posible es desde X_l. Si se fija un exceso d en impares del visitante sobre el origen, la equivalencia se conserva con ese exceso.

La [exclusión de seis](lean/RelojSeis.lean) obliga a toda visita a X_l a emplear l+34+q impares con q≥1. El exceso es 6+q. Para q≤51, si j+l es el reloj del visitante, su origen m es menor que n exactamente cuando

    2ʲ < A·3^q.

En efecto, con v=34+q, j=v+d y d≥0, se tiene

    3ᵛm < 2ʲ(X+1) ≤ 3ᵛ(m+2ᵈ).

La segunda desigualdad se deduce por inducción de 2ᵘ(Tᵘm+1)≤3ʷ(m+2^(u−w)), con w=w(u,m). Se cancelan las potencias de la racha. Para cada q basta comparar en j=⌊log₂(A·3^q)⌋ y j+1, en k=0 y en pendientes. Pasado el umbral, al aumentar d se duplica el término del error y también el lado opuesto. [RedondeoSeis.exacto](lean/RedondeoSeis.lean) prueba este criterio incluso en el primer representante. La cota 51 es el alcance certificado aquí.

### Deshacer la racha

Retirar primero las inversiones impares finales que siguen la racha del origen. Si se retiran las l, se llega a X. En otro caso, cuando aún faltan i>0 de esos impares, se empieza por una inversión par y se continúa hasta retirar el último de los i impares. Si se usaron r pares se obtiene

    U=2ʳ(X+1)−b.

Como se prueba en [Rachas sin tope, §2](../RACHAS_SIN_TOPE.md#2-los-desvíos-se-cuentan-con-1), b>1 es impar, b≤2ʳ, y su primera llegada a 1 por F, mitad en pares y (3b−1)/2 en impares, usa i impares y r pares. Se incluye la rama directa (r,b,i)=(0,1,0). La descripción es reversible para i≤l. Al aplicar F a b y T a U, la suma evoluciona desde 2ʳ(X+1), multiplicada por 1/2 en cada par y por 3/2 en cada impar. Antes de cada paso es par porque 2ˡ divide X+1. Las paridades coinciden y se llega a X_i, de donde se sigue hasta X_l.

Invertir U con un contador j que comienza en r. Faltan 34 impares para agotar la potencia de 3 del coeficiente de k. Con e impares todavía disponibles la pendiente es 2ʲ3ᵉ. Al llegar a e=0 queda una raíz y+2ʲk. Una continuación de a pasos con q impares exige un único k módulo 3^q. Basta guardar el primer cruce 2^(j+a)<A·3^q de cada palabra. El prefijo hasta ese cruce ya da un menor y usa como máximo los impares de la palabra entera. Esas prolongaciones se unen por restos para evitar duplicados.

### Clases con adelanto, sin excepciones iniciales

Si q≤Q, sólo hacen falta raíces con j≤⌊log₂(A·3^Q)⌋−Q, porque a≥q y la diferencia de la derecha no decrece con Q. Hasta Q=20 es 63, hasta Q=22,23 es 64. Hay 751 raíces con j≤64, sólo tres por desvíos. Para esas tres se tiene (r,b,i)=(8,115,2) y j=64. Las cuentas siguientes corresponden al éxito **en alguna fecha previa** con el exceso admitido. Se expresan en clases del k libre, con la congruencia binaria de h impuesta por separado.

| Exceso máximo | Módulo de k | h=45 | h≥46 |
|---:|---:|---:|---:|
| 10 | 3⁴ | 0 | 0 |
| 11 | 3⁵ | 1 | 1 |
| 26 o 27 | 3²⁰ | 119041661 | 119041661 |
| 28 o 29 | 3²² | 1093284382 | 1093284385 |

La clase de exceso 11 es 99 módulo 243, ya verificada para toda fecha anterior en [Lean](lean/AntesSeis.lean). En el corte de 20 cifras, 119041599 clases eran conocidas. El lado derecho de la terna de 16 se reúne con el centro en 23 por siete pasos de T, verificables alzando el prefijo fijo. El lado izquierdo ya tiene un visitante de cero pasos. Los caminos que pasan por el centro o el derecho de 16 emplean cuatro cifras ternarias de t en el propio cambio t=1825774398+81·2²⁶k. Las otras 20 reproducen el ensayo de 24 cifras de t. La [primera cuenta](evidencia/anterior6.csv) deja 62 clases adicionales.

Al pasar a 22 cifras, 35768625 códigos de primer cruce directo son distintos y 13859192 ya estaban cubiertos. Los tres desvíos dan k≡30715828151,14873712757,17806212996 módulo 3²², fuera del conjunto directo. En cada uno, con y la correspondiente [raíz](evidencia/otras6.csv),

    m=2²² · (y+1+2⁶⁴ k)/3²² − 1

llega en 88 pasos, 58 impares, a T⁴⁴n cuando l≥2. Para esa fecha n ha gastado 30 impares. La primera reunión con exceso permitido 28 en esas tres clases es exactamente 44. Una reunión antes de 44 llegaría a X o al primer impar de la racha y quedaría recogida sin el desvío de dos impares.

## A · Permitir todo gasto y todo reloj

Cada límite de reloj finito se decide en densidad por congruencias ternarias y comparación de pendientes. Una vez fijado h, el objetivo X_l es afín e inyectivo de tamaño O(n), aun al fijar una congruencia binaria adicional. La [cota de la imagen tardía](../../revision20261209/VISITAS_SIN_TOPE.md) permite tomar primero el límite de n y luego el del reloj. Por tanto la densidad existe y coincide con la de la unión creciente de las clases ternarias. En particular, los adelantos posibles crecen en la ley ternaria al aumentar l. Se agregan los desvíos con i=l, sin cambiar los ya admitidos.

Para acotar lo no contado en 22 cifras se incluyen todos los desvíos, incluso i>l. En la etapa e>0, parar al llegar a j+e=73. Hasta entonces la [primera inversión](control/negativas6.cpp) comprueba 2ʲ3ᵉ≥A en cada nodo, con un solo empate, de valor inicial ≥N. Después, j+e no decrece. Un múltiplo de 3 con e>0 ya no permite retirar más impares. Aplicar el [potencial de los tres sitios](../TRES_SITIOS.md#techo-aun-sin-límite-de-reloj-del-visitante).

1. Desde una raíz completa, a los a pasos y q impares la masa de cruces futuros es a lo sumo A²·3^q/4^(j+a). Los dos hijos suman lo mismo que el padre. En un primer cruce ese valor domina 3^(−q). Se cobran los primeros cruces con q>22 hasta a=300 y el potencial restante.
2. Con e>0, sólo una paridad de la cantidad de pares anteriores a la siguiente inversión impar es legal. El factor en la suma es a lo sumo Σ_{b≥0}4^(−1−2b)=4/15. Por tanto se carga A²·4^(−j)·(4/15)ᵉ.
3. Para r≥39, se aplica la misma cota en e=34, j=r. Hasta r=51 se cuentan los b. Desde 52 hay como máximo 2^(r−1) impares por r gracias a la unicidad de la primera llegada. La suma restante de 4^(−r) es a lo sumo 2^(−52).

La [cota racional total](evidencia/cota6.txt) es menor que 0,008607661. Restarla de la proporción libre en 22 cifras prueba los intervalos. Para la condición previa se divide el resultado por 3367742802/3²⁰, ya que cada clase descartada entonces da una reunión antes de h. El argumento admite sólo condiciones fijas antes de dejar crecer n. No da una cota sobre los visitantes de un entero individual con gasto arbitrario.

### Reproducción y alcance

`bash comprobar.sh anterior6` reproduce la [frontera](evidencia/negativas6.csv), las [clases por sitios](control/anterior6.cpp), el [contraste por códigos de palabra](control/otras6.cpp) y el [cálculo en fracciones](control/cota6.py). Python comprueba las 751 raíces por bloques, las tres identidades y la cuenta de primeros cruces por dos procedimientos. En el segundo, al total binomial de palabras terminadas en impar se le restan las extensiones de cada cruce anterior, todas con hora inicial determinada por el umbral. Los censos grandes, la densidad y el potencial son externos a Lean. `bash comprobar.sh racha6` comprueba las reglas de redondeo y la exclusión hasta once.
