# Vicuñas y Ratón · Las V lejanas y los nueves

[Conversación de fase 5](../../fase5.md#las-tres-preguntas) ·
[Mapa de aportaciones](../../MapaDeAportacionesEInvestigaciones.html#identidad) ·
[Complex](../mapa20261011/MapaDependenciasComplex.html)

**Apunte para la conversación del 21 de diciembre.** Se cierra aquí el
argumento que estaba en curso. El alcance de Lean se indica por separado.
No se ha iniciado una tanda ni modificado la cobertura.

## Qué quiere decir que dos V sean la misma

Usamos el mapa clásico \(C\) en los positivos, incluso después de 1.
Divide por dos en pares y envía un impar \(x\) a \(3x+1\).
Una [V](../../FASE_2_RATON_CON_COLLATZ.md#la-copa-y-las-uves) es un sitio
\(v=6k+4\), con entradas distintas \(2v\) y \(2k+1\), para \(k\ge0\).
Dos sitios comparten identidad, \(v\sim u\), si \(C^i v=C^j u\)
para ciertos enteros \(i,j\ge0\). Se admiten ramas distintas, sin plazo
ni distancia prefijados. Que una V esté más arriba en el dibujo no
define una desigualdad entre sus valores.

Cada V tiene otras V arbitrariamente arriba. En efecto, \(4v\) es una V
que regresa a \(v\) en dos pasos. Para cualesquiera alturas \(h,k\ge0\),

\[
  4^h v\sim 4^k u\quad\Longleftrightarrow\quad v\sim u.
\]

La misma operación funciona en cualquier componente hipotética. Por eso
la existencia de copias lejanas deja abierta la pregunta de Omar. En
cambio, **si todas las V por encima de algún valor compartieran una
misma identidad, Collatz quedaría demostrada**. Se suben por separado
una copia de cada V y otra de 4 hasta pasar el corte. Se baja la
identidad a las originales. Todo positivo alcanza una V al dividir hasta
un impar y aplicar C. La V del 4 llega a 1.

También bastaría que cada V mayor que 4 compartiera identidad con
alguna V de valor menor. El descenso es de representantes por buen
orden. No se exige que la trayectoria visite al representante. En
cada clase el mínimo positivo \(m\) es impar, pues un par tiene su
mitad en la clase. Su primera V en orden de valor es \(3m+1\),
porque la correspondencia entre impares y V conserva el orden y la
identidad. Si hubiera otra clase, esa V sería su primera excepción
al descenso aunque tuviera infinitas V más arriba.

**Control simbólico.** [Uves.lean](lean/Uves.lean) importa la
[igualdad identitaria](../raton20261212/IgualdadIdentitaria.lean).
`menor_iff` traslada el descenso de impares a V. `distancia` permite dos
alturas arbitrarias. `descenso`, `lejanas` y `desde_un_corte` dan equivalencias
con Collatz. En `lejanas` la comparación estricta se hace con la V
original, antes de elevarla. Lean 4.35.0-rc2, consultas `#print axioms`
con `propext` y `Quot.sound`. Queda abierta la hipótesis de conexión global.

## El primer cruce entre ramas distantes

**Argumento escrito a partir de F4-351.** Dados dos conjuntos de V
que sean progresiones aritméticas infinitas de paso positivo, se pueden
elegir en ellos dos subprogresiones emparejadas. Se puede pedir que
ambas caminen más de cualquier plazo prefijado \(H\) antes de su primer
cruce y que haya una diferencia prefijada \(d\ge0\) entre sus dos
relojes clásicos. «Primer» significa que en los dos tramos hasta ese
cruce la única pareja de sitios iguales es la de los extremos finales.
Se intercambian los lados para la otra orientación.

1. Elegir \(x_0\) en la primera progresión e \(y_0\) en la segunda con
   \(C^H x_0\ne C^{H+d}y_0\). Es posible porque
   \(C^{H+d}y\ge y/2^{H+d}\). Conservar en cada progresión el resto de
   su elegido módulo \(2^{H+d}b\), con \(b\) mayor que ambas imágenes.
   Así la desigualdad se mantiene para cualquier pareja de las dos
   subprogresiones. Cada paso conserva la congruencia perdiendo como
   máximo un factor dos. Llamemos A y B a esas subprogresiones.
2. Aplicar [F4-351](../fase4_20261218/PUENTE_ESCALA.md#f4-351-dos-restos-arbitrarios-una-sola-regla)
   a \(2^d A\) y \(2B\). Usar un módulo común \(2^j a\), con \(a\)
   impar, haciendo \(j\) suficientemente grande. Se pueden omitir
   términos iniciales. En el atajo T, que incorpora la división tras
   cada paso impar, se obtiene
   \(T^\ell(2^d X)=T^{\ell+1}(2Y)\) con pesos iguales.
   Quitando las divisiones iniciales, para \(q\ge0\) quedan

   \[
   X=X_0+Dq\in A,\quad Y=Y_0+2^dDq\in B,\quad D=2^{\ell-d}a,
   \qquad T^{\ell-d}X=T^\ell Y .
   \]

   Los pesos cuentan los pasos impares. Las paridades hasta esos dos
   cortes son fijas en cada lado, por [alzar](../zorro20261213/Reinicios.lean).
   Con peso común \(w\), los relojes clásicos son \(I=\ell-d+w\)
   e \(I+d\). Se eligió \(j\) de modo que \(\ell>H+d\).
3. En esos dos tramos cada sitio es afín en \(q\). Si se han dado
   \(p\) pasos impares y \(e\) divisiones, la pendiente es
   \(D3^p/2^e\) a la izquierda y \(2^dD3^p/2^e\) a la derecha, usando
   los contadores de cada lado. Por los factores 2 y 3, la igualdad
   de pendientes exige el mismo número de impares y exactamente
   \(d\) divisiones más a la derecha. Toda igualdad entre funciones
   tiene por tanto fechas \(i,i+d\). Cada coincidencia entre funciones
   distintas ocurre a lo sumo para un \(q\). Hay solo finitas parejas
   de fechas. Se omite un prefijo que incluya esas excepciones.
4. Elegir el primer \(i\) con funciones idénticas. Existe por el paso
   anterior y el encuentro en \(I,I+d\). Si \(i\le H\), prolongar la
   igualdad contradice el primer paso. Luego \(i>H\). No hay encuentro
   anterior dentro del rectángulo de fechas. Los dos predecesores son
   distintos y dan el mismo sitio, una auténtica V del mapa clásico.

El paso 2 usa [DosProgresiones.une](../fase4_20261218/lean/DosProgresiones.lean).
Los demás pasos de este argumento son escritos. Se han elegido familias
dentro de las progresiones. **No se ha conectado una pareja que Omar
elija de antemano.** Ahí está la diferencia entre encontrar cruces
a cualquier distancia y forzar que toda la copa pertenezca a una sola red.

## Qué podría repetirse al ganar un nueve

En [Ciervas](../../nuevasfusion.py) la cuenta nueva de un nivel se
relacionaba con la primera fusión de la pareja de consecutivos estudiada,
a igual reloj del atajo y con la condición de peso de la clase.
La ficha histórica 145 figura como medición. La [regla local](../../lemasdeperras.lean)
no traslada ese recuento a toda prueba de reunión con un menor.
En los padres varían el visitante y los dos relojes. Un salto del
porcentaje no identifica por sí solo una V.

Si dos avances añaden casillas enteras, tomar una progresión en cada
avance. Para orígenes impares \(x\) se puede usar la progresión de sus
V \(3x+1\). El argumento anterior permite elegir dos filas
\(X_q\sim Y_q\) para todo \(q\). Esto conserva la posibilidad de
que distintas parejas pertenezcan a distintas redes. Una pregunta
más exigente sería si \(X_q\sim Y_{q+1}\) para todo \(q\) suficientemente
grande. Por transitividad se uniría toda una cola de \(X_q\). Esa cola
es una progresión y, por la [ley del mínimo](../zorro20261213/cruce20261218/LEY.md),
toda clase existente aparece con proporción positiva en ella.
Así, ese segundo enlace bastaría para Collatz. Queda sin demostrar.
El desplazamiento compara familias elegidas. La pregunta original
sobre las V lejanas sigue admitiendo cualquier par de ramas.

## Qué significaría llegar a todos los nueves

* \(99{,}\overline{9}\,\%=100\,\%\) como número real. Si la población
  fija tiene \(D\) casillas de igual peso y se prueban garantías para
  casillas completas que se acercan al total, en cuanto falta menos de
  \(1/D\) de la población no cabe ni una casilla pendiente. El cierre de
  todos los padres, con [Quince menos](../zorro20261213/QUINCE_MENOS.md),
  daría el descenso universal.
* Si el número de casillas aumenta, puede quedar una rama fija o ir
  cambiando el menor pendiente. La [nota de anoche](../../papers/fase4_20261220/PATRONES.md)
  contiene dos filtros con las mismas proporciones y desenlaces opuestos.
  En la [criba con signo](../fase4_20261218/CEROS.md#lo-que-falta-para-todos-los-parámetros)
  se pueden agrupar los cortes en bloques de longitud variable, siempre
  que las profundidades elegidas crezcan sin límite. El rechazo es
  definitivo. Por eso el criterio de eliminar a cada entero fijo se
  conserva al agrupar. Entre dos cortes, la casilla de representante
  \(t<2^K\) se desdobla en representantes \(t+2^K q\). Solo \(q=0\)
  conserva a ese mismo entero como representante. Que los demás sigan
  vivos no decide qué ocurre con él.
* Si contamos V que se unen a una V menor, las excepciones son las
  primeras V de cada clase. Tienen densidad cero entre las V por
  [Regresos](../fase4_20261218/REGRESOS.md#a-qué-conjuntos-se-aplica),
  pues dos excepciones distintas nunca se encuentran y el conjunto de V
  es una progresión de densidad positiva. En cambio, si contamos V
  que comparten identidad **con 4**, demostrar proporción límite uno
  sí bastaría. En la progresión \(6k+4\), cualquier otra clase tendría
  peso positivo por la [ley de fase 3](../zorro20261213/cruce20261218/LEY.md).
  La segunda proporción sigue abierta. No se conoce su valor a partir
  de las coberturas de fase 4.

El [rastreo de antecedentes](rastrear.py) compara las claves de Complex
con el registro y las filas históricas en modo de lectura. Pasó sobre
las 3342 fichas disponibles. La selección textual localiza fuentes y
no certifica las demostraciones. Se consultaron las señaladas arriba.
