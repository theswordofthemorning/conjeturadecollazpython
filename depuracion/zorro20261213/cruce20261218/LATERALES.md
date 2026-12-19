# Ratón y Leonas · Cuánto se gana al elegir el lado

[Pregunta original](../victus3_20261218/PAUSA.md) · [Código](CODIGOS.md) · [Fechas](FECHAS.md) · [Casillas binarias](SUBFAMILIAS.md) · [Controles](CONTROL.md)

En los positivos, \(T\) toma \(x/2\) o \((3x+1)/2\) según paridad,
incluso después de 1. Un certificado para \(n>1\) es una reunión con
algún positivo menor en dos relojes libres. El corte \(H\) limita las
consultas de la criba. El encuentro efectivo de las órbitas puede ocurrir
mucho después. El resultado se expresa en densidad natural entre los
orígenes, junto con el recuento exacto que la produce.

## El resultado conjunto

Dejar \(n=r+589824t,\ t\ge0\) con \(r\) en [la lista de 6800](../padres_tres_20261215.txt).
La primera columna de fracciones usa esos 6800 padres con igual peso.
La segunda incorpora el resto del laboratorio por el teorema de Ratón.
Cada fracción mide lo **pendiente de esta prueba**, sin afirmar que un
miembro de ese resto carezca de socio.

| Corte \(H\) | Pendiente entre los 6800 | Pendiente global |
| ---: | ---: | ---: |
| 30 | 0,245055 | 0,00282520 |
| 48 | 0,0732035 | 0,000843954 |
| 64 | 0,0307282 | 0,000354261 |
| 128 | 0,00141866 | 0,0000163555 |
| 640 | \(2,93218\cdot10^{-12}\) | \(3,38047\cdot10^{-14}\) |
| 8192 | \(1,15371\cdot10^{-127}\) | \(1,33010\cdot10^{-129}\) |

[Datos exactos](evidencia/lectura.csv). Entre los cortes desde 30,
el primero con menos de un milésimo global pendiente es 46, con
**99,9082140 %** cubierto. En 45 se alcanza 99,8956608 %. Sin las
marcas adicionales de 16 y 30, la prueba lateral pasa ese umbral
en 48. [Detalle hasta 128](evidencia/plazos.csv). Son coberturas de
reunión con menor. Para visitas a una altura fija véase
[Visitas](VISITAS.md).

## Qué se suma y qué se resta

En el paso 30 se retienen 14 bits bajos de \(t\), 14 cifras ternarias
del mismo \(t\) y el signo final. Los dos restos se pueden elegir por
separado por coprimalidad. En el último sitio \(T^{30}n\), cada signo
tiene densidad \(1/2\) a restos fijos por [Equilibrio](lean/Equilibrio.lean).
Hay \(6800\cdot2^{15}3^{14}=1065752631705600\) unidades de igual
densidad. Si una decisión anterior depende del signo, se reconstruye
desde el signo final con la misma trayectoria. Las siguientes filas se
aplican en orden, cobrando únicamente lo que seguía pendiente.

| Regla añadida | Unidades nuevas | Pendientes | Padres que mejoran en ese paso |
| --- | ---: | ---: | ---: |
| [Base y tres sitios](../TRES_SITIOS.md) | 774016157567856 | 291736474137744 | |
| Centro en 30, dos cifras adicionales | 26652304680 | 291709821833064 | 260 |
| Lado elegido en 16 | 240572494220 | 291469249338844 | 4390 |
| Lado elegido en 30 sin cifras adicionales | 30094251494426 | 261374997844418 | 6800 |
| Hasta dos cifras en 30 | 7147287690 | 261367850556728 | 547 |
| Hasta cuatro | 50827269863 | 261317023286865 | 2865 |
| Hasta cinco | 96111250875 | 261220912035990 | 5665 |
| Hasta siete | 53259479294 | 261167652556696 | 6761 |

[Etapas](evidencia/etapas.csv) · [Detalle por padre](evidencia/m30.csv).
Los 6800 conservan resto positivo en este corte. La primera fila reúne
los descensos de pendiente, la prueba \(F_2\) a 30, visitas a \(n\) o
\(3n+2\), al centro de 16 o a ambos lados de 16. En la parte binaria
hay 44 665 360 ramas altas y 34 575 106 restantes tras \(F_2\), tal
como en [Enlaces posteriores](../ENLACES_POSTERIORES.md). La segunda
fila reproduce el avance del centro con cuatro cifras de \(n\) en
total en esa consulta, dos de ellas ya fijadas por el padre.

### Inversión sobre el mismo parámetro

Al fijar \(j-16\) bits en \(t\), los tres objetivos en \(j\) tienen
pendientes \(3^{w+1},3^{w+2},3^{w+3}\), respectivamente izquierda,
centro y derecha, con \(w=w_j(n)\). Se invierte por \(2y\) o
\((2y-1)/3\) cuando sea entero. Desde un objetivo con exponente \(e\)
la pendiente del visitante tras \(k\) pasos inversos y \(p\) impares
es \(2^k3^{e-p}\) mientras \(p\le e\). Después, cada impar fija una
cifra ternaria más y la pendiente queda en \(2^k\) sobre el parámetro
refinado. La referencia pasa a ser \(9\cdot 2^j3^q\), con
\(q=\max(0,p-e)\). Se comprueba el orden de las constantes al primer
cruce de pendiente, incluyendo el caso de igualdad cuando proceda.

[Marcas en 16](control/marcas16.cpp) recorre bloques de pares seguidos
por la inversión impar. Hasta \(q=14\) bastan 41 pasos. Descontados
los ya cubiertos, quedan tres posibilidades para cada resto de \(t\)
módulo \(3^{14}\), según esté libre, tenga sólo la izquierda o sólo
la derecha visitada. Se agrupan por \(t\bmod3^7\) para cruzarlas con
la segunda consulta.

[Marcas en 30](control/marcas30.cpp) mantiene la misma referencia
\(t\). Desde \(2^{30+l}\) tras consumir los factores de tres, la
continuación de \(a\) pasos y \(q\) impares requiere
\(2^{l+a}<3^{q+2}\) para ganar. Para las ramas que aún siguen,
\(l\ge4\). Un primer cruce con \(q\le7\) sólo puede caer en
\(q=2,4,5,7\). En efecto, \(a\ge q\) y al quitar el último impar se
debe volver al lado de pendiente mayor. Se marcan los restos compatibles
con cada cruce y se eliminan duplicados al unir el centro y el lado.
[Complemento en 16](control/contrastar16.cpp) y
[contraste individual en 30](control/contrastar30.cpp) usan la inversión
paso a paso. Coinciden [todas las columnas](evidencia/conf16.txt) y
[los diez recuentos y el perfil](evidencia/conf30.txt).

### De 30 a 8192

El [perfil en 30](evidencia/per30.csv) da la masa pendiente por
\(w=19,\ldots,30\), por cada unidad \(c=T^{30}n\bmod729\) y por
signo. Hay 11 664 coeficientes. Desde allí se aplica la
[prueba de precios](CODIGOS.md) con \(D=6\), es decir hasta 5, 6 y 7
impares en el visitante de izquierda, centro y derecha. La prueba
análoga sin marcas empieza en 16 con 382 pares distintos de peso y
resto entre los padres. Se conservan las dos ramas en cada transición
del código y se eliminan las que ya tienen visita por precio.

Para el precio estricto, [BasesAltas](lean/BasesAltas.lean) comprueba
que los \(6800\cdot128\) orígenes con \(t<128\) descienden en algún
paso \(16+8i,\ i\le45\). De ahí [Desde128](lean/Desde128.lean)
deduce que todo mínimo de clase mayor que uno sería al menos
75 497 472. Esto cubre la hipótesis de tamaño de [Precio](../victus3_20261218/lean/Precio.lean)
y [PrecioLateral](../victus3_20261218/lean/PrecioLateral.lean).
Para todo \(n>1\), una visita desde un positivo con precio ganador
en los relojes permitidos implica reunión con un menor. Si el cálculo
de congruencias propusiera un antecesor no positivo, al iterar T desde
él se permanecería en los no positivos, incompatible con un objetivo
positivo. La izquierda de un origen aún candidato a mínimo es positiva.

Al extender la consulta hasta \(H\) el denominador entre los padres
es \(6800\cdot2^{H-15}3^{14}\). Para el recuento se invierte la
recurrencia en GMP y se multiplica el número de continuaciones por cada
masa del perfil. La [propagación hacia delante](control/avance.cpp) suma
las mismas masas por otra implementación. Coinciden los
[enteros](evidencia/avance.csv) en las seis fechas de la tabla. Un
[tercer contraste](control/resumen.py) usa Python hasta 128.
La inversión, los censos de C++ y los cruces de datos son externos a
Lean. Véanse las [huellas](evidencia/equipos.sha256).

## Dos comparaciones que conservan sus propias bases

1. **Sin las marcas de los cortes 16 y 30.** Con \(H=8192,\ D=6\),
   frente al centro solo, mejoran los 6800. La media de fracción
   pendiente pasa de \(1,5216779354\cdot10^{-127}\) a
   \(1,3455208872\cdot10^{-127}\). El mínimo es
   \(2,2979560115\cdot10^{-128}\) en 2625 padres, entre ellos 212383.
   El máximo es \(2,5660026515\cdot10^{-126}\) en cinco, entre ellos
   65535. En [Extremos](evidencia/extremos_lados.csv) las sumas usan
   \(6800\cdot2^{H-15}\) y cada extremo \(2^{H-15}\).
2. **Sólo el piloto 212383.** Se conservan las marcas de 24 cifras de
   \(t\) en 16, 14 en 30 y la [serie de seis](../victus3_20261218/SUFIJOS_SEIS.md).
   En el denominador \(2^{H-15}3^{24}\), el descuento de la serie
   considera sólo los 3 367 742 802 restos que siguen libres y, dentro
   de ellos, sólo las continuaciones que pasan esta criba. Por encima
   de \(H\) la suma geométrica aporta dos medias unidades por resto.
   Con \(H=8192\) se pasa de \(1,9400880469\cdot10^{-128}\) a
   \(1,7255095562\cdot10^{-128}\) del piloto, una reducción relativa
   del 11,06024497 %. [Numeradores](evidencia/resumen_lados.csv) y
   [huellas](evidencia/piloto.sha256).

Cada comparación se hace sobre el mismo conjunto de orígenes en los
dos sentidos. No se añade el descuento del piloto al resultado conjunto.
La [serie desde 29](FECHAS.md) ya está cubierta en el paso 30.
