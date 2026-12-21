# Vicuñas · Clases que se reúnen por cualquiera de las dos salidas

[Cinco padres](CINCO.md) · [Vecino](VECINO.md) · [Altura](ALTURA.md)

En \(P_r(t)=r+2^{16}9t,\ t\ge0\), se eligen los cinco padres cuyo
primer bloque de dieciséis entradas del atajo \(T\) es impar.
En toda esta nota \(T\) divide el par por dos y envía el impar a
\((3x+1)/2\), también después de 1. La reunión exige \(0<y<x\)
y admite relojes diferentes. \(H(x)\) es su primera fecha del lado
de \(x\), infinita si nunca ocurre.

## F4-154. Un certificado basta para toda una columna

Fijar \(g\in\{0,1\}\) y definir \(X_g(x)=3^g(x+1)-1\).
Al escribir \(x+1=2^s u,\ u\) impar, se tiene \(s\ge16\).
Un visitante menor que \(x\) que alcance \(T^{16}X_g(x)\) en
cualquier fecha garantiza \(H(x)\le s+2\). Para \(g=0\) hay cita
ya en 16. Para \(g=1\) se continúa \(s-16\) pasos por ambos lados
y se aplica [F4-150](CINCO.md), con \(x-1\) disponible si la
otra salida es la elegida. En particular esta cota sobre \(H(x)\)
puede crecer con \(x\).

Para la columna \(t=a+3^b q,\ 0\le a<3^b,\ q\ge0\), tomar
\(x_0=P_r(a)\). Basta verificar un par \(z,l\) con
\[
 \begin{split}
  0<z<x_0,\qquad T^l z&=T^{16}X_g(x_0),\\
  p=w_l(z)&\le18+g+b,\\
  C=2^l3^{18+g+b-p}&\le2^{16}3^{2+b}.
 \end{split}                                                     \tag{1}
\]
Aquí \(w_l\) cuenta entradas impares antes de la fecha \(l\).
Sirve \(y=z+Cq\), porque ambos destinos aumentan en
\(3^{18+g+b}q\) y el visitante conserva su palabra. La desigualdad
final preserva la ventaja estricta inicial.

[ColumnasPar](lean/ColumnasPar.lean) comprueba este criterio con
\(i\ge2\) en lugar de 16. Se pide \(i\le s\) en el miembro al que
se aplica la conclusión. Esto se sigue de \(2^i\mid x_0+1\).

### Dos enumeraciones

* [Inversión del destino](control/clasesDerecha.py). Se parte de
  \(Y=3^{16+g}(r+1)/2^{16}-1\). Un prefijo inverso da
  \((2^l(Y+3^{18+g}t)-c)/3^p\). Duplicar incrementa \(l\) y
  duplica \(c\). Un paso impar inverso añade además \(3^p\)
  e incrementa \(p\). La divisibilidad final implica la de todos
  los prefijos, al ser 2 invertible módulo 3. Cada paso impar
  inverso es positivo cuando es legal. Se resuelve la congruencia
  en \(t\), de grado \(\max(0,p-18-g)\), y se comprueba (1) en
  su menor representante. Se pueden omitir duplicaciones finales,
  que aumentan al visitante. La última desigualdad de (1) impone
  \(l\le16+\lfloor\log_2(3^{2+b})\rfloor\). Un prefijo que ni
  siquiera puede cumplirla completando todos los pasos impares
  restantes se descarta. Es legítimo dejar de ramificar una vez
  certificada la columna.
* [Marcas y ganancia](control/gananciaDerecha.cpp). Se enumeran
  las marcas \(m\) de [F4-143](HUELLAS.md) con \(j\le16\) y \(e\)
  pares. Se invierte desde \(3^g2^e(x+1)-m\) hasta la primera
  ganancia \(3^v>3^g2^{e+k}\) en \(k\) pasos, con
  \(v\le b+2+g\). Sólo se necesitan los \(e\) que satisfacen
  \(3^{b+2+g}>3^g2^{e+b+2+g}\). Se resuelve la congruencia
  en \(x\) y se traduce a \(t\). Esta segunda ruta sirve de
  contraste. La validez en los primeros representantes se
  justifica por las comprobaciones de (1) del primer recorrido.

A 14 cifras coinciden los dos bits de pertenencia para cada una de
las \(5\cdot3^{14}=23914845\) clases. El [resumen](evidencia/derecha.csv)
guarda cada nivel del primer recorrido. La [huella del archivo](evidencia/clasesDerecha.sha256)
corresponde al nivel 14 de ambos, en orden de padre y de parámetro.

Padre | Directas | Derechas | En ambas | En la unión
---:|---:|---:|---:|---:
65535 | 13793 | 926807 | 8355 | 932245
262143 | 65951 | 227617 | 6087 | 287481
327679 | 279583 | 2277 | 8 | 281852
458751 | 225866 | 65312 | 485 | 290693
524287 | 938377 | 55282 | 2309 | 991350

## F4-155. Cruce con los 373 bits adicionales

Para cada padre conservar el recuento binario de
[F4-114](VECINO.md), incluido el descuento de la palabra de 34
donde proceda. En los cinco padres de peso 16 sustituir el número
de columnas ya retiradas por el tamaño de la unión de F4-154.
En los demás mantener [F4-76](CIFRAS.md) hasta \(b=12\), prolongando
cada columna conocida por sus \(3^{b-12}\) copias si \(b>12\).
A igual número de cifras se recuperan todas las columnas directas
anteriores en los cinco padres.

Cada clase módulo \(2^{373}3^b\) es una pareja de clases en ambos
módulos por el teorema chino del resto. Si quedan \(N_r\) binarias
y \(V_r\) ternarias después de las respectivas pruebas, se mantienen
en el filtro \(N_rV_r\) casillas. Esto descuenta los solapamientos.

En el [cruce de los 6800 padres](evidencia/unionDerecha.csv), a
12 cifras el peor caso queda por debajo de 0,471175 por millón,
y a 14 por debajo de 0,470187 por millón. En ambos niveles el
máximo lo da 327679. Son cotas por cálculo externo, con el mismo
denominador dentro de cada nivel. El reloj del socio sigue libre.

Desde esta carpeta, `bash control/comprobarAltura.sh 4 derecha`
reconstruye los dos recorridos y el [cruce](control/unirDerecha.py).
Las casillas restantes sólo indican que faltan certificados en este
filtro. La [versión con más pruebas binarias](ALTURA.md) conserva
las mismas columnas.
