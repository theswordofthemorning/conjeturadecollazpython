# Vicuñas y Leonas · Cuántas ramas se juntan en el mismo origen

[Inicio](README.md) · [Las filas y sus dos columnas](CodexBFilas.md) ·
[Primera reunión](../../depuracion/fase4_20261218/RELOJ_NATURAL.md)

Conservar el origen da una forma de leer cuántas veces aparece como
extremo menor. Una fila \(n=3k+1\) lleva la flecha \(F(n)\to b(n)\).
Para contar las que llegan a \(x\) basta seguir al propio \(x\) hasta
su primer encuentro con un menor, cuando esa fecha es finita.

## El recuento exacto

Sean \(t_i=T^i x\), con el atajo y reloj libre del socio, y
\(H=H(x)\). Los sitios de las filas son
\[
 \mathcal S=\{t\equiv2\bmod3\}\ \cup\ \{t\equiv1\bmod6\}.
\]
La primera parte corresponde a las filas pares \(n=2t\), es decir a
las **V clásicas**. La segunda corresponde a las filas impares \(n=t\).
Cada \(t\) de esta lista aparece en una sola fila.

El menor de la fila es \(o(t)\). Un sitio tiene \(o(t)=x\) si y solo
si \(x\) lo alcanza antes de \(H\), con el convenio de admitir todo
plazo finito cuando \(H=\infty\). Si \(H<\infty\), los sitios anteriores
a \(H\) son distintos. Repetir un sitio antes de \(H\) permitiría
adelantar también la primera visita. Por tanto
\[
 \#\{n:b(n)=x\}=D_H(x),\qquad
 D_j(x)=\#\{0\le i<j:t_i\in\mathcal S\}.
\]
Cada flecha tiene un origen mayor distinto por inyectividad de \(F\).

Si \(H=\infty\), \(x\) es el mínimo de su clase. Si entra en ciclo,
se cuentan los sitios **distintos** de la cola y de una vuelta.
Si escapa, después del primer paso el resto nunca es cero y de dos
sitios consecutivos al menos uno está en \(\mathcal S\). Hay entonces
infinitas filas con menor \(x\). De hecho hay infinitas filas pares,
pues todo impar da un sitio de resto 2 en el paso siguiente y no existe
una cola de pares positivos.

**Demostrado en Lean.** [CodexBArbol](lean/CodexBArbol.lean) formaliza
las filas, la terminación de las flechas estrictas, los sitios distintos
y la equivalencia
\[
 x\in\mathcal O\quad\Longrightarrow\quad
 (x\notin F(\{3k+1\}))\ \Longleftrightarrow\
 (\text{hay infinitas filas con } b(n)=x).
\]
[CodexBGrado](lean/CodexBGrado.lean) da el conjunto exacto y la
cardinalidad, incluidas las filas pares, cuando \(H\) es finito.

## Qué se conserva al agrupar capas

Escribir \(E_j\) para la cuenta de sitios de resto 2 y \(I_j\) para
la de sitios de resto 1 módulo 6 antes de \(j\). Entonces
\(D_j=E_j+I_j\). Poner \(\delta(t)=2-(t\bmod3)\) y \(w_j\) igual al
número de entradas impares antes de \(j\). Para \(x\) impar vale
\[
 \boxed{\quad 2E_j+I_j+\delta(x)=j+w_j+\delta(t_j).\quad}
\]
Cada paso da esta igualdad. En las entradas de resto 2 paga dos
unidades y en las de resto 1 módulo 6 paga una. Una entrada múltiplo
de tres solo es posible al principio, donde se supone impar.
Al sumar, las correcciones interiores se cancelan. Se pueden agrupar
intervalos de cualquier longitud y se conservan los dos extremos.
[CodexBGrado.ley](lean/CodexBGrado.lean).

En particular \(j+w_j\le2D_j+2\). En un mínimo \(m>1\), el lema
`Raices.pendiente` exige \(94j<149w_j\) para \(j>0\). Junto con la
cuenta anterior da
\[
                   243j<298(D_j(m)+1).
\]
Esto se aplica al **mismo** \(m\), en todo plazo. En caso de fuga
son filas distintas. En caso de ciclo se cuentan visitas con repetición
después de la primera vuelta. [CodexBGrado.muchas](lean/CodexBGrado.lean).

**Ejemplo en Lean.** \(H(27)=59\) y hay exactamente 53 filas
con menor 27. Es el miembro \(t=0\) del padre 27. La cuenta incluye
las filas impares. [CodexBControles.testigo27](lean/CodexBControles.lean).

**Consecuencias de las citas archivadas.** En
[las cuatro llegadas](evidencia/CodexBCitas.csv) se descompone cada
entero en padre y parámetro. Por ejemplo, el miembro con \(t=2036\) del
padre 110127 tiene \(H=397\) según [F4-319](../../depuracion/fase4_20261218/PRIMER_GLOBAL.md).
Antes de 397 hay 354 sitios seleccionados. Son 354 orígenes distintos
cuyas flechas llegan a ese entero, sin tener que reconstruirlos uno
a uno. Es una conclusión sobre un miembro concreto. No se extiende
a una subfamilia completa.

## Qué se ve al seleccionar esperas largas

**Deducción escrita a partir de F4-344 y las cotas por padre.** Tomar
uno de los 6800 padres fijos y condicionar por \(H>j\) en densidad
natural relativa al parámetro. Poner \(\alpha=\log_3 2\) y
\(q=1-\alpha\). Al crecer \(j\) se concentran los cocientes siguientes.
\[
 \frac{E_j}{j}\longrightarrow\frac1{1+q},\qquad
 \frac{I_j}{j}\longrightarrow\frac{\alpha q}{1+q},\qquad
 \frac{D_j}{j}\longrightarrow1-\frac{q^2}{1+q}.
\]
Aquí \(j\) es el tramo observado, sin conocer el futuro del origen.

En efecto, el último impar antes de la entrada determina el resto en
esa entrada. El paso impar deja resto 2 y cada par siguiente alterna
el resto. Para \(E_j\) se cuentan finales de la forma \(1\,0^{2a}\)
antes de la entrada, con \(a\ge0\). La probabilidad inclinada de uno
de esos bloques es \(\alpha q^{2a}\). Para \(I_j\) el final debe ser
\(1\,0^{2a+1}\) y la entrada actual impar, con probabilidad
\(\alpha^2 q^{2a+1}\). La entrada inicial cuesta a lo sumo una unidad.

Fijar primero un largo \(K\). Llevan al menos \(K\) pasos sin impar
solo los sitios precedidos por el bloque \(0^K\), salvo los \(K\)
sitios de borde. Por [F4-344](../../depuracion/fase4_20261218/CAMBIO_FLECHAS.md)
las frecuencias de la lista finita de bloques se concentran
exponencialmente en sus valores inclinados. El bloque omitido tiene
frecuencia límite \(q^K\). Basta elegir \(K\) según el error deseado
y sumar las dos series geométricas. Para cada error fijo, la
probabilidad condicional del fallo es exponencialmente pequeña.

El mismo límite vale para las **cantidades totales** divididas por
\(H\) o por \(j\), condicionado por \(j<H<\infty\).
De [Espera libre](../../depuracion/fase4_20261218/ESPERA_LIBRE.md)
se obtiene, para cada \(\epsilon>0\), un cociente exponencialmente
pequeño entre las colas en \(\lfloor(1+\epsilon)j\rfloor\) y \(j\).
El segmento extra aporta a lo sumo \(H-j\). Los casos \(H=\infty\)
tienen densidad cero según esa misma cota. En particular hay
arbitrariamente muchos orígenes distintos con un número **finito**
de hijos tan grande como se pida, dentro de cada padre.

Esta última sección depende de las pruebas escritas y sus insumos
indicados en fase 4. Las frecuencias típicas no se atribuyen al
posible contraejemplo. Para él sí rigen la identidad determinista y la
cota con 243 y 298 en cada prefijo.

