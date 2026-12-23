# Qué cuesta leer un solo viaje

Codex B · R263–269 y R282–286 · 22 de diciembre de 2026  
[Cuatro cifras](CodexBCuatroCifras.md) · [Primera pareja](CodexBFechaDeUnaPareja.md) · [Varias ramas](CodexBTriangulacion.md) · [Idea de Omar](CodexBDeLoInfinitoALoFinito.md)

Toda la página trata del atajo T con división incluida y del primer
retorno positivo U a los sitios de resto 2 u 8 módulo 9. Se sigue
después del 1. Las cifras se leen en la posición de salida de cada
enlace U. A da 0, C da 1, D da 2 y tanto B como E dan 3.
Raíz → cualquier padre \(P_r(t)=r+589824t\) → cualquier subfamilia
a b bits y h tritos. La entrada común de lectura es \(T^2 P_r(t)\)
y no cuesta fijar bits ni tritos.

## R263–266 · El tamaño puede depender del viajero

**Demostrado en Lean.** Fijado un sitio x, un alfabeto de q
marcas y una ventana de d marcas, con d positivo, son equivalentes

* Para cada longitud b positiva es posible recuperar b cifras leyendo
  d marcas, una por bloque de b enlaces, en una cola del viaje.
* Es posible para la sola longitud \(b=(q^d)!\).
* El viaje por U acaba en un ciclo de longitud a lo sumo q.

Para cada b se permite elegir una función de los sitios a las q
marcas, un comienzo de cola y un desplazamiento de lectura. Se exige
que dos inicios cualesquiera de la cola con las mismas d marcas
tengan las mismas b cifras a partir del desplazamiento. La posición
inicial puede ser cualquiera de las de la cola.

**Por qué un ancho solo basta.** Hay a lo sumo \(q^d\) lecturas.
Cuando \(b\ge q^d\), tampoco hay más de \(q^d\) palabras de
\(q^d\) cifras en la cola desplazada. La [prueba por palabras
de un solo viaje](cruces/CodexBPalabrasDeUnSoloViaje.lean) da un
período de a lo sumo \(q^d\). Al elegir b divisible por todos los
períodos posibles, cada una de las d marcas que se leen en el
ciclo ve exactamente el mismo sitio. Basta una marca. Repetir el
argumento con q en vez de \(q^d\) da el período máximo q.
En sentido inverso basta dar una marca diferente a cada sitio
del ciclo. El caso q igual a cero carece de función de marcado.
[Lectura y período](cruces/CodexBLecturaEnUnaSolaCola.lean) ·
[Ancho común](cruces/CodexBPrecioDelPeriodo.lean).

Para **un viaje**, que exista algún q sirve exactamente para
detectar repetición. Para **todos los viajes**, la existencia de
un q común equivale a la conjunción de finitas clases identitarias
y ausencia de fugas. Equivale también a que haya memoria finita
en el sentido de la red de 45. [Las equivalencias](cruces/CodexBLaCotaQueFalta.lean)
no aportan todavía ese q. En cambio para todo b fijado de antemano
la lectura de b letras en todos los sitios ya tiene [alfabeto óptimo
de \(4^b+1\)](CodexBCuatroCifras.md). Son órdenes de elección distintos.

## R267–269 y R282–283 · Cuántas palabras buscar antes de un regreso

Denotemos por \(p_x(K,N)\) el número de palabras distintas de K
cifras con inicios entre 0 y N incluidos. La última cifra usada
está en \(N+K-1\) para K positivo. Escribimos \(x_i=U^i x\).

**Demostrado en Lean.** Si \(x<2^w\) y \(N\ge w+K\), entonces

\[
  p_x(K,N)\le K\quad\Longleftrightarrow\quad
  \exists i<j\le K,\quad x_i=x_j .
\]

La [primera prueba](cruces/CodexBCuantasPalabrasAntesDeVolver.lean)
pedía \(w+3K\). Su [argumento finito](cruces/CodexBMorseEnUnTramoFinito.lean)
y la [lectura entre sitios acotados](cruces/CodexBCuatroCifrasHastaUnaAltura.lean)
son antecedentes. La [nueva prueba](cruces/CodexBUnPlazoMasCorto.lean)
usa el [intercambio de anchos](CodexBFechaDeUnaPareja.md) para
reducir la pregunta a dos palabras iguales de N cifras iniciadas
en \(i<j\le K\).

En un tramo de d enlaces sólo las cifras distintas de 3 pueden
subir. Si hay c de ellas, la altura inicial menor que \(2^a\)
da una altura final menor que \(2^{a+c}\). Supongamos que y y
\(U^d y\) coinciden en \(a+d\) cifras. Las ventanas de d cifras
que empiezan en 0 y a tienen la misma cantidad c de cifras distintas
de 3 por desplazamiento. En la segunda ventana hay alguna porque
una racha de a treses desde \(y<2^a\) es imposible y la coincidencia
permite desplazar hacia la derecha de d en d. Su última posición e
satisface \(e+1\ge a+c\). El tipo al leer e fija hacia atrás las
filas y, por ello, el resto de las dos alturas módulo
\(9\cdot2^{\mathrm{tiempo}(y,e)}\ge9\cdot2^e\).
Ambas caben en ese módulo. La igualdad de alturas se sigue.
[Cuenta de las cifras que pueden subir](cruces/CodexBCuantasCifrasPuedenSubir.lean).
Se aplica con \(y=x_i,\ a=w+i,\ d=j-i\).

**Aplicación.** Si x evita el 1, para \(K\le1822\) y cada i hay
al menos K+1 palabras distintas de K cifras entre las posiciones
de salida i y \(2i+w+K\). El número 1822 procede del
[límite de período de U](cruces/CodexBCincoPosiciones.lean).
Con K mayor el mismo resultado requiere excluir el período correspondiente.

## R284–286 · Un solo ancho para tiempo y longitud

La cifra que confunde dos letras tiene un reloj exacto. Para un sitio y,

\[
 D(y)=\frac{29y-2(y\bmod9)}{9},\qquad
 c(y,n)=\left\lfloor\frac{5n+[y\bmod9=2]}2\right\rfloor .
\]

**Demostrado en Lean.** Hay n treses seguidos desde y si y sólo si
\(2^{c(y,n)}\mid D(y)\). Al salir por B se cumple
\(8D(Uy)=3D(y)\) y se llega al tipo 8. Al salir por E se cumple
\(4D(Uy)=D(y)\) y se llega al tipo 2. La primera cifra ya
se caracteriza por la divisibilidad correspondiente. Inducción da
la fórmula para todo n, incluido n impar. Como \(0<D(y)<4y\),
una racha de n treses obliga a \(2^{2n}<4y\).
[Prueba de la fórmula](cruces/CodexBLaDistanciaDeLosTres.lean).

Elija h con \(3^h(x+1)\le4^h\). Basta \(h=3w\) si \(x<2^w\).
Entonces para **todo** \(k\ge2h\) y \(i<j\le k\),

\[
    (\text{k cifras desde i})=(\text{k cifras desde j})
       \quad\Longleftrightarrow\quad x_i=x_j .
\]

La [cuenta de altura](cruces/CodexBAlturaSegunLasCifras.lean) cobra
un factor \(3/2\) sólo a cada cifra distinta de 3. En los últimos
\(d=j-i\) lugares de la palabra de k cifras hay la misma cantidad
c de estas cifras que en los primeros d lugares. Alguna está presente,
pues \(x_i<2^k\) y una palabra entera de treses sería imposible.
Por periodicidad del tramo la ausencia en los últimos d lugares
obligaría a que la palabra entera fuera de treses. Hay por tanto
una posición e de cifra distinta de 3 con \(e+1\ge k-d+c\ge i+c\).

Si todavía \(e+1<h\), entonces \(i<h\). La racha de h+1 treses
desde \(U^{h-1}x_i\) sería imposible por la fórmula de D, pues
ese sitio es menor que \(2^{2h}\). Hay una posición posterior
con \(e+1\ge h\) y cifra distinta de 3. Con el e así elegido
las dos alturas caben en \(2^{e+1}\) por la cuenta de subidas.
La misma congruencia de las filas las identifica.
[Separación y recuento](cruces/CodexBSeparaLosSitiosDeUnViaje.lean).

En particular una fuga tiene k+1 dibujos diferentes para cada k
de ese rango. Una repetición real es visible en todos los anchos
que alcanzan sus dos extremos. La cuestión global es forzar
alguna repetición en cada viaje y reconocer el ciclo final.
El paso a [dos ramas cualesquiera](CodexBTriangulacion.md) necesita
controlar la racha final aun sin periodicidad entre las lecturas.

