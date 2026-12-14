# Densidad de las fechas de primera entrada

[Paridades de entrada](PARIDADES_DE_ENTRADA.md) · [Adelantos](DESFASES_DE_MARCA.md)

Usamos el atajo T sobre positivos, T(x)=x/2 en pares y (3x+1)/2 en impares, sin detenerlo en 1. Para b≥1 sea U(b)=(9^b−1)/8. Para y≥1 sea E(y) el conjunto de t≥0 tales que algún U(b) visita y por primera vez en el paso t. Cada fecha cuenta una sola vez. Escribimos

    δ(y) = limsup al crecer Q de sup_{a≥0} # (E(y) ∩ [a,a+Q)) / Q.

Los extremos son enteros. Esta densidad superior de Banach permite desplazar la ventana. Para cada Q fijo la densidad es a lo sumo el supremo de los cocientes a esa longitud, por partición en bloques y un resto. Finitos y traslaciones no alteran la densidad. Una unión finita satisface la cota por la suma.

**Si δ(y)>0, en toda banda [Y/2,Y) suficientemente alta hay al menos c·Y enteros z que visitan y y tienen a su vez δ(z)>0.** Se puede elegir c=δ(y) ln 3 / (1600(n+1)) para cualquier n natural con 4800·2^(−n)≤δ(y) ln 3. Bastan Y>y e Y≥2^(100n).

## Agrupar por la entrada bajo Y

Descartamos los finitos b con U(b)<Y. Antes de visitar y, o al visitarlo, la órbita entra por primera vez bajo Y en un z de la banda. Sólo una división puede cruzar así. La fecha original es la fecha de ese cruce más la primera demora de z a y, fija para cada z. Los z de densidad cero aportan una unión finita de densidad cero, pues el cruce es también la primera visita a z. Sea Z el resto de sitios de la banda que visitan y y tienen densidad positiva.

En una ventana de ancho Q elegimos un testigo por fecha y agrupamos por z. Dentro de cada grupo las fechas t de cruce siguen siendo distintas y caben en un intervalo de ancho Q. Sea s el número de impares de los pasos 0,…,t−1 desde U(b). El ajuste

    A(b,t) = ln (2^t (8z+1) / 3^(2b+s))

es suma de aportes positivos, cada uno ≤1/x si sale del sitio x, por [ProductoMarcas](ProductoMarcas.lean). Para z fijo, dos ajustes difieren en valor absoluto en |d ln 2−p ln 3| con 0<d<Q y p entero.

Hay Q arbitrariamente grandes para los que esa distancia es al menos e=ln 3/(2Q). En efecto, fijado H, se elige una tolerancia positiva menor que todos los errores para 1≤d≤H y 0≤p≤d. Ninguno se anula. Si hay una aproximación mejor, sea Q el primer denominador que baja de esa tolerancia y P su numerador. Para d<Q el determinante Qp−dP no puede anularse, pues el error de la fracción proporcional con d menor sería aún más pequeño. Por tanto ln 3≤Q·error(d,p)+d·error(Q,P)≤2Q·error(d,p). Si nunca se baja de la tolerancia, basta tomar Q grande. Los p exteriores al intervalo dan de inmediato la cota. Véase [BloquesEntrada.longitudes](BloquesEntrada.lean) para el rango interior.

Tomando en cada grupo no vacío un recorrido de ajuste máximo A_z, el número de fechas retenidas es a lo sumo

    |Z| + (Σ A_z) / e.

## Coste conjunto de los recorridos elegidos

Se cuentan sólo visitas anteriores al cruce. Entre todos los recorridos hay a lo sumo

    #T^k([0,R)) + k |Z|

visitas a x<R. Quitando los últimos k pasos de cada recorrido, los sitios k pasos después de esas visitas son distintos. Una coincidencia fijaría el mismo primer cruce futuro, luego el mismo z, el mismo recorrido elegido y la misma distancia restante. Por [ImagenesEntrada](ImagenesEntrada.lean), para 2^(100r) divisor de R positivo,

    #T^(100r)([0,R)) ≤ 3·2^(−r) R.

El conteo separa los pesos ≥60r con el momento Σ 2^s = 3^(100r) R / 2^(100r). Para los demás pesos acota la altura de la imagen.

Tomemos 2^m≤Y<2^(m+1) y 100n≤m. En la banda [2^(m+j),2^(m+j+1)) para j≥0 ponemos R igual al extremo alto, r=n+⌊j/100⌋ y k=100r≤m+j. El coste de la banda queda acotado por

    6·2^(−n−⌊j/100⌋) + 100(n+j)|Z| / 2^(m+j).

Sumando se obtiene Σ A_z ≤ 1200·2^(−n) + 200(n+1)|Z|/2^m. Al dividir la cuenta de fechas por Q y hacer crecer las longitudes admisibles, |Z|/Q desaparece y queda

    δ(y) ln 3 ≤ 2400·2^(−n) + 800(n+1)|Z|/Y.

Esto da el enunciado, también si Z fuera vacío. Es una prueba escrita. [PresupuestoEntrada](PresupuestoEntrada.lean) y [AjustesEntrada.cuenta_fechas](AjustesEntrada.lean) formalizan la versión finita con bandas de razón 2^100. Para 2^(100m)≤Y y n≤m su cota de coste es 6·2^(100−n)+200(n+1)|Z|/2^(100m). La mejora de constantes con bandas de razón dos y el paso a densidad quedan fuera de Lean.

## Aplicación a los adelantos

Para x con órbita inyectiva sea A(x) el conjunto de h≥0 con T^(h+t)U(b)=T^t x para algún b≥1 y t≥0. Entonces

    d*(A(x)) = sup_{K≥0} δ(T^K x).

Cada conjunto E(T^K x) desplazado en −K y restringido a los no negativos está contenido en A(x). En sentido inverso, para cada D hay K tal que de dos adelantos distintos a distancia ≤D al menos uno ya coincide a tiempo K, por [tramo_inverso](DesfaseInverso.lean). Una visita a T^K x es única por inyectividad de su futuro. Los adelantos restantes tienen separación >D, luego densidad superior de Banach ≤1/(D+1). Hacer crecer D da la igualdad.

Esto exige una población de antepasados en cada banda si los adelantos tienen densidad superior de Banach positiva. La [densidad natural cero](DESFASES_DE_MARCA.md#densidad-cero-también-cuando-u-sale-antes) no decide esa premisa. Tampoco se ha probado que tal población sea imposible.

## Comprobación

[Control independiente](control_entradas.py) y [salida](evidencia_entradas.txt) con las opciones de [comprobar_clases.sh](comprobar_clases.sh). Entre los primeros 512 índices, 509 cruzan desde arriba bajo 128, con 24 sitios y 47 pares de sitio y bloque de 485 pasos. El máximo es de dos fechas en un mismo par. Se usan P=306 y Q=485, con 3^(2QP−1)<2^(2Q²)<3^(2QP+1). El control compara enteros y fracciones. La muestra no estima δ.
