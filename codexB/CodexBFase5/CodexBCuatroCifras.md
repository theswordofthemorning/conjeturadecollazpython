# Cuatro cifras, una marca más y el coste de leer un mapa de V

Codex B · Fase 5 · R251–262 · 22 de diciembre de 2026  
[Cinco letras](CodexBCincoLetras.md) · [Copias consecutivas](CodexBCopiasDeUnBloque.md) · [Cálculo](control/CodexBCuatroCifras.py) · [Resultados](evidencia/CodexBCuatroCifras.txt)

## Qué se hizo finito

Se escribe una sola marca cada b enlaces, con \(b\ge1\). La regla para producirla puede usar el entero completo donde empieza el bloque. Se pide recuperar **los dos relojes de cada uno de los b enlaces**, en orden, leyendo un número fijo de marcas consecutivas. También se autoriza un desplazamiento fijo entre el principio de la lectura y el principio de lo que se recupera.

**Demostrado en Lean.** El número mínimo de valores posibles del alfabeto es
\[
                    \boxed{4^b+1}.
\]
Bastan la marca actual y la siguiente. La misma cifra mínima vale si se pide recuperar sólo las b letras de salida o si se piden las b filas completas. Una fila incluye letra, tipo de destino y los dos relojes. [R259, letras y filas](cruces/CodexBAlfabetoOptimoPorBloque.lean) · [R260, sólo los relojes](cruces/CodexBElPrecioDeLosRelojes.lean).

| Enlaces por marca | Mínimo con ventana fija | Bloques diferentes si se graban todas las filas | Bloques que vuelven al tipo inicial |
|---:|---:|---:|---:|
| 1 | 5 | 8 | 3 |
| 2 | 17 | 32 | 17 |
| 3 | 65 | 128 | 63 |
| 4 | 257 | 512 | 257 |
| 5 | 1025 | 2048 | 1023 |
| 6 | 4097 | 8192 | 4097 |
| 7 | 16385 | 32768 | 16383 |
| 8 | 65537 | 131072 | 65537 |

En la última columna se exige igualdad de restos módulo 9. El sitio de llegada puede ser distinto del inicial. Los valores son recuentos exactos reproducibles. La tercera y cuarta columnas corresponden respectivamente a \(2\cdot 4^b\) y \(4^b+(-1)^b\).

### Qué permite afirmar sobre la conjetura

Incluso dentro de la clase del 1 se necesita todo este alfabeto si se exige el mismo criterio de lectura para todos los sitios de la muestra. Se conserva el coste al exigir que esos sitios se visiten por encima de un umbral dado y después de una fecha dada, desde viajeros de una subfamilia elegida. La regla de codificación se puede adaptar a la muestra. [Mínimo por subfamilia en Lean](cruces/CodexBMismoPrecioEnCadaSubfamilia.lean).

Este alcance importa para interpretar los muros de la fase 5. Conservar los datos locales de un viaje y predecir su destino son tareas distintas. El valor \(4^b+1\) mide el primer problema. La afirmación abarca **un conjunto de viajes**. Para un único viaje que llega a 1, pasado el primer 2 bastará siempre una marca.

## R251–253 · El origen de la marca adicional

El sitio tiene tipo 2 u 8 según su resto módulo 9. Se usan las [ocho filas de U](CodexBCincoLetras.md#r182183--leer-los-relojes-con-dos-letras-consecutivas). Cada nuevo enlace termina al alcanzar el siguiente sitio mediante T. Se escribe A como 0, C como 1, D como 2 y tanto B como E como 3.

* Desde la derecha, conociendo el tipo final y la cifra, se recupera la fila. Cualquier lista de b cifras con cualquiera de los dos tipos finales se realiza. [Construcción y congruencia exacta](cruces/CodexBCuatroCifrasYElExtremo.lean).
* Desde la izquierda, una cifra distinta de 3 fija la letra en esa posición. Ya se pueden reconstruir hacia atrás todas las letras anteriores. En B y E se cumple \(5U(x)\le 2x\). De ahí que una racha de treses acabe en todo sitio positivo. La lectura infinita en cuatro cifras identifica el sitio exacto. Dos colas iguales con posibles desfases identifican la misma clase de reunión. [Prueba de ambas afirmaciones](cruces/CodexBFinDeLosTres.lean).
* En una lista finita que incluye algún símbolo distinto de 3 queda fijado el tipo de partida. Eligiendo ese mismo tipo al final se obtiene la única manera de cerrar el bloque en tipos. Si sólo hay treses, cada fila cambia el tipo. Para b par se puede cerrar de dos maneras y para b impar de ninguna. Una cadena de treses de cualquier longitud finita admite los dos tipos iniciales. [Clasificación en Lean](cruces/CodexBCuandoCierranCuatroCifras.lean).

Para codificar se toman los \(4^b\) valores de la lista de cifras. Únicamente en la lista de puros treses se separan los dos tipos de salida. Así cada marca revela su tipo inicial. La marca que sigue da el tipo final de la precedente. Con esto queda decodificado todo el bloque anterior. [Fórmula en Lean](cruces/CodexBUnaMarcaAdicional.lean). En el programa la cifra se complementa mediante \(d\mapsto3-d\) y se guarda primero la menos significativa. La lista ambigua recibe los códigos 0 y \(4^b\).

## R254–257 · Por qué no hay otra codificación con una marca menos

La demostración permite una regla \(g(x)\) arbitraria, incluso una que tenga en cuenta todo el futuro de x. No se exige que g sea calculable ni que sea función del resto de un módulo. Para cada x se mira
\[
             g(x),g(U^b x),\ldots,g(U^{b(d-1)}x),
\]
con d fijo. Se pide determinar las b letras que empiezan en \(U^a x\), con a fijo. El caso de cualquier ventana con pasado finito queda incluido desplazando el comienzo.

### 1. La diferencia que se conserva

Asignemos al tipo 2 el valor \(+2\) y al tipo 8 el valor \(-3\). Denótese esa función por \(\sigma\). Cualquier bloque finito de filas tiene cuatro extensiones a la izquierda por una fila. Los tipos iniciales de esas extensiones se distribuyen así.

| Tipo de inicio original | Inicios de tipo 2 | Inicios de tipo 8 | Suma de valores |
|---:|---:|---:|---:|
| 2 | 2 | 2 | −2 |
| 8 | 3 | 1 | 3 |

Por tanto al anteponer b filas hay \(Q=4^b\) extensiones con palabras de b letras distintas y la suma de sus signos vale \((-1)^b\sigma\). Son extensiones de un **bloque finito** y el entero de llegada puede variar. Para un entero exacto las preimágenes son otro problema. [Capas en Lean](cruces/CodexBCuatroEntradasDeCadaBloque.lean).

### 2. Un mínimo obliga a usar todos los códigos anteriores

Supongamos que bastan Q marcas. Para cada bloque de \(bn\) filas, incluido el caso de longitud cero con tipo inicial fijado, se consideran todas las listas de \(d+n\) marcas observadas que realizan ese bloque a partir del desplazamiento a. Alcanza con que la muestra contenga tramos arbitrariamente largos para cada dibujo finito. Así todos esos conjuntos son no vacíos. Sea m el menor de sus tamaños. [Definiciones](cruces/CodexBGruposDeCodigo.lean).

Se elige un bloque con tamaño m. Al anteponer b filas se producen Q conjuntos nuevos. Son disjuntos porque el lector debe distinguir las b primeras letras. Cada uno tiene tamaño al menos m y la reunión tiene a lo sumo Qm elementos, pues borrando la primera marca queda un código del conjunto original. Por igualdad, cada nuevo conjunto tiene tamaño m y se han utilizado todas las maneras de añadir una marca delante de cada código original.

[Separación](cruces/CodexBSeparaLosGrupos.lean) · [Igualdad de los cardinales](cruces/CodexBIgualdadEnElGrupoMenor.lean).

### 3. El signo no puede perderse y a la vez volverse constante

El lector determina el signo de salida con d marcas. Sumemos ese resultado al anteponer sucesivamente k marcas de todas las maneras posibles a un grupo mínimo. Por la igualdad anterior, el total es
\[
                        m(-1)^{bk}\sigma.
\]
En \(k=d\) las d primeras marcas son las recién creadas. La suma resulta independiente del grupo inicial porque se usaron todas las listas de longitud d con la misma multiplicidad m. Los grupos mínimos tendrían que compartir el mismo signo. Sin embargo al anteponer b filas a uno de ellos reaparecen grupos mínimos cuya suma de signos es \((-1)^b\sigma\) en lugar de \(Q\sigma\). Estas cantidades difieren porque \(Q>1\) y \(\sigma\ne0\). [Contradicción e indistinguibilidad en Lean](cruces/CodexBCincoConCualquierDemoraFija.lean).

### 4. Si se piden únicamente los relojes

El par de relojes \((L,P)\) de un enlace determina su tipo de llegada. El tipo de salida y el par de relojes determinan la letra de salida. Leyendo dos bloques consecutivos de relojes se recuperan b letras desplazadas un enlace. La cota inferior anterior sigue vigente. Se piden las medidas por enlace, no se ha establecido la misma cota para los dos **totales** de un bloque.

## R261–262 · El mismo precio dentro de cada clase y cada subfamilia

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia \(t=t_0+2^i3^j s\), a i bits y j tritos. Se fija cualquier positivo z, incluso 1, y un umbral H. Se observan sólo sitios x con las tres condiciones

1. \(x>H\).
2. x comparte clase con z.
3. Hay algún \(s>H\) y una fecha \(k>H\) con \(T^k(P_r(t_0+2^i3^j s))=x\).

Cualquier bloque de filas se puede realizar por encima de un tamaño inicial arbitrario y en la clase de z. Para ello se elige en su progresión un sitio que llegue exactamente a un representante de z coprimo con tres. Se vuelve a usar la [libertad de destino en progresiones](cruces/CodexBCualquierProgresion.lean) desde la subfamilia hasta ese sitio. Si el tamaño inicial supera \(2^{4N}H\), los siguientes N sitios siguen por encima de H. En consecuencia la muestra satisface la hipótesis del mínimo m. [Construcción](cruces/CodexBTodasLasMarcasEnUnaClase.lean) · [Aplicación a cada clase y al 1](cruces/CodexBMismoPrecioEnCadaSubfamilia.lean).

## Controles

El [programa independiente](control/CodexBCuatroCifras.py) enumera todos los bloques hasta b=8, recupera sus filas por pasos directos, verifica las sumas de signos y comprueba el criterio de [copias seguidas](CodexBCopiasDeUnBloque.md). Para cada bloque cerrado en tipos impone tres copias y rompe la cuarta en una progresión con paso \(9\cdot73\cdot3^2\). Entre los bloques del control, el único punto fijo entero positivo es 2. El segundo control decodifica desde \(T^2r\) los primeros b enlaces de los 6800 viajeros de índice cero para \(1\le b\le5\). [Recuento exacto](evidencia/CodexBCuatroCifras.txt).

