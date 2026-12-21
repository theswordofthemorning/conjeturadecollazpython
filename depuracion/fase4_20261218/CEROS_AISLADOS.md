# Leonas y Perdices · Repetir la salida por cero

[Fin de racha](FIN_DE_RACHA.md) · [Bandas de los representantes](REPRESENTANTES.md) ·
[Tabla de recuentos](evidencia/aisladas/resumen.csv)

Usamos \(T(x)=x/2\) en el par, \((3x+1)/2\) en el impar positivo.
Se sigue tras 1. A fecha \(J\), \(W=w_J(x)\) cuenta los impares
antes de esa fecha y \(Z=T^J x\). En \(x=r+589824t,\ t\ge0\)
fijamos \(t\bmod 2^{373}\) y \(t\bmod 3^b\), \(0\le b\le14\).
El paso de la casilla a fecha \(J\) es \(2^J3^u,\ u=2+b\).

## F4-260. Rachas con una salida repetible

En los [6800 representantes](evidencia/118.csv) de F4-118, tomar la
columna \(t\equiv t_0\bmod3^b\). Se consideran las casillas binarias
de esa columna. Se buscan palabras de paridad después de 16 que
mantengan la ausencia de [cierre](FIN_DE_RACHA.md) por las tres
visitas \(D,L,R\) a la precisión elegida. Se admiten todos los
relojes del visitante y toda prolongación binaria finita.

El ensayo usa rachas de unos separadas por un cero. En la primera
racha se pueden contar unos ya disponibles en el destino de 16.
Para \(u=16\) en los cinco padres de peso 16, se puede empezar
con un cero. Antes del segundo bastan 18 unos nuevos. Cada cero
aumenta en uno el número de pares gastados, que interviene en la
longitud exigida a la racha siguiente. Las 43 combinaciones de
cabecera y las longitudes iniciales están en [Grupos](evidencia/aisladas/grupos.csv).

## F4-261. Una banda que vuelve a quedar libre

A la precisión \(u\), exigir **ausencia de pase en todas las bandas**
\[
 I_h(Z)=[3^h(Z+1)-2^h,\ 3^h(Z+1)),\qquad h\ge0 .
\]
Un pase a \(V\in I_h(Z)\) tiene
\[
 T^d y=V,\quad p=w_d(y)\le W+h+u,\quad
 2^d3^{W+h}\le2^J3^p,\qquad y<x\text{ si hay igualdad}.
\]
Se conceden todas las pendientes estrictas incluso antes de
comprobar el orden de \(x,y\). Las bandas libres impiden \(D\)
en \(h=0\) y \(R\) en \(h=1\), pues \(Z\bmod3\) vale 1 o 2.
En particular impiden el cierre.

Se parte de \(J=16\) con \(x=a=r+589824t_0\).
[F4-118 y F4-125](REPRESENTANTES.md) verifican la condición de
reserva. Todo visitante de una banda empieza al menos en \(a\).
Además, si \(y<2^{16}(Z+1)/3^W\), su precio no puede ser
estrictamente ventajoso. Ese límite sobre \(y\) se sigue de
\(3^p y\le2^d V\) y del precio del pase. Por tanto están libres
las bandas. La invariancia de [F4-257](lean/PrecioLibre.lean)
extiende la propiedad a la columna entera, en las dos direcciones.

**Paso impar.** Supongamos \(3^W>2^J\). Al leer un uno la
desigualdad se conserva. Si se llega a \(3^h(TZ+1)-M\) con
\(1\le M\le2^h\), el visitante tiene que dar al menos un paso por el
precio. Retirar su último bit \(i\). Se llega entonces a la banda
\(h+1-i\) de \(Z\), con diferencia \((2M+i)/3^i\) respecto a su
extremo superior. Se conserva el precio. Por tanto, un uno conserva
libres todas las bandas.

**Paso par.** En lo que sigue \(J=j+n,\ W=w+n\), con
\(2^j\le3^w,\ n>0,\ Z+1=3^n v\) y \(Z\) par. No se necesita
interpretar \(n\) como el número exacto de unos precedentes. Sean
\(c,s\) enteros no negativos tales que
\[
   3^u<2^{u+c+1},\qquad j+c\le w+s,\qquad
                   s\ge1,\qquad 2^{n+s}<3^n .                 \tag{1}
\]
Entonces \(3^W>2^{J+1}\). Un pase a \(I_h(Z/2)\) necesita un
último paso en el visitante. Sea \(U\) el sitio antes de ese paso,
\(i=U\bmod2\). Se tiene \(h\ge i\), ya que para \(h=0\),
\(Z/2\equiv1\bmod3\) no admite preimagen impar. Con \(g=h-i\)
y \(1\le M\le2^h\),
\[
            3^i U=3^h(Z+1)+3^h-2M-i.
\]
Como \(2^{h+1}\le3^h+1\), resulta
\[
            3^g(Z+1)-1\le U<3^g(Z+1)+3^g.                    \tag{2}
\]
Retirando el último paso queda un pase de peso efectivo \(W+g\).
El extremo izquierdo de (2) lo impide la banda libre de índice \(g\).
Para lo demás hay que excluir
\[
             T^d y=3^{n+g}v+D,\qquad 0\le D<3^g .            \tag{3}
\]
Aquí \(d,p\) son el reloj y el peso **tras** retirar el último paso.

Un hecho útil es que si \(T^l z=3^q t+D\), con \(q=w_l(z)>0\),
entonces \(3^q\le2^l D\). Por [la cota estricta](lean/FranjaPalabras.lean)
se tiene \(z\ge2^l t\). Restar \(2^l t\) conserva el peso y deja
destino \(D\). La entrada restante es positiva, pues el peso es
positivo. Aplicar ahora la cota de la pendiente.

* Si \(p\le n+g\), el precio da
  \(3^p/2^d\ge3^{w+n+g}/2^{j+n}>3^g\), de modo que \(p>0\).
  En (3), aplicar el hecho anterior con \(q=p\) da contradicción.
* Si \(p>n+g\), separar un sufijo de \(n+g\) impares y \(l\)
  pasos. Por [F4-257](FIN_DE_RACHA.md),
  \(d+(w+n+g)\le j+n+p+c\). El prefijo necesita al menos
  \(p-n-g\) pasos, luego \(l\le n+s\). Aplicar el mismo hecho
  al sufijo daría \(3^{n+g}\le 2^l D<2^{n+s}3^g\), imposible.

Se conservan las bandas libres. La demostración se puede repetir
sin una cota previa para el número de ceros.

[BandasLibres](lean/BandasLibres.lean) formaliza la entrada bajo
la premisa de reserva, los traslados y el paso impar.
[FrentePositivo](lean/FrentePositivo.lean) excluye (3).
[CeroAislado](lean/CeroAislado.lean) verifica (2), el paso par
y el bloque completo con descuento inicial. [Axiomas](evidencia/aisladas/axiomas.txt).


## F4-262. Cuántas palabras quedan fuera del alcance del criterio

Escribir \(W_0=w_{16}(a)\), \(Y=T^{16}a\). Tomar
\[
 A=\max\{k\le W_0:3^k\mid Y+1,\quad 3^{W_0-k}\ge2^{16-k}\},
 \quad c=\lfloor u\log_2(3/2)\rfloor,\quad s_0=16-W_0+c .
\]
El valor \(A\) sigue disponible al levantar la entrada. Si después
de 16 se leen \(l\) unos, el nuevo sitio más uno es divisible por
\(3^{A+l}\). En (1) se puede tomar \(j=16-A,\ w=W_0-A,\ n=A+l\).

Poner \(d(s)=\min\{n\ge1:3^n>2^{n+s}\}\). Antes del primer cero
se exigen \(r_0=\max(0,d(s_0)-A)\) unos. Después de haber leído
\(i\ge1\) ceros, se piden \(r_i=d(s_0+i)\) unos nuevos antes del
siguiente. El número de palabras de longitud \(m\) es
\[
                 \sum_{k\ge0}\binom{m-\sum_{i<k}r_i}{k} ,
\]
tomando cero cuando el índice superior es menor que el inferior.
Con \(k\) ceros se retiran las rachas obligatorias y quedan libres
las posiciones de los ceros en la palabra abreviada. El cálculo
por [longitudes](control/palabrasAisladas.py) y el de [último bloque](control/renovacionAislada.py)
coinciden en las 645 filas. Se cotejaron también las 22575
combinaciones de grupo, nivel y longitud de 0 a 34, y los visitantes
a \(D,R\) en 86 [ejemplos de los bordes](evidencia/aisladas/bordes.csv)
con el máximo número de ceros de la regla.

En \(m=373\) se obtiene el siguiente **mínimo de casillas sin cierre**
por el método, contando una sola columna por palabra cuando se usan
tritos. El mínimo sale de \(W_0=11,A=0\). Esas mismas palabras
de paridad se pueden usar en todos los padres. La correspondencia
con los bits de \(t\) depende de la cabecera.

Tritos de \(t\) | Cada uno de los 6800 padres | Cada uno de los cinco de peso 16
---:|---:|---:
0 | 87 331 653 035 512 793 | 1 625 851 179 247 940 219 497
14 | 3 205 755 530 514 | 3 377 994 771 206 347

Cada palabra se prolonga indefinidamente, incluso exigiendo infinitos
ceros. Como todo prefijo finito se realiza en la casilla y el cierre
se conserva, ningún árbol finito de extensiones binarias la retira
por esas tres visitas y ese presupuesto. La fracción de esta tabla
es muy pequeña frente al resto que se intenta cubrir. El resultado
no aumenta la cobertura de F4-259, ni determina la trayectoria
de un entero positivo fijo, ni descarta otros encuentros.

[Quince niveles](evidencia/aisladas/resumen.csv) · [Control de bordes](control/bordesAislados.py).
Desde esta carpeta ejecutar `bash control/comprobarAisladas.sh datos`
y `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarAisladas.sh formal`.
Se reutilizan los censos de representantes, sin repetirlos.
