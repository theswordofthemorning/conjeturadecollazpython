# Leonas y Perdices · De dos filas a todas las bandas

[Fin de racha](FIN_DE_RACHA.md) · [Ventana para un destino](INTERVALO_VISITA.md) ·
[Árbol común](ARBOL_COMUN.md) · [Reproducción](control/comprobarSalidas.sh)

Se continúa tras 1 con \(T(x)=x/2\) en par y \((3x+1)/2\)
en impar. A fecha \(J\) sean \(Z=T^Jx,\ W=w_J(x)\), cuenta
de impares en \(0,\ldots,J-1\). La precisión es \(u\) con paso
\(2^J3^u\). Se conserva la definición de [pase](FIN_DE_RACHA.md),
permitiendo al visitante cualquier reloj y un precio de pendiente
estricta aunque su inicio sea demasiado alto en el representante.
En empate el inicio ha de ser menor. Escribimos \(S\) cuando
faltan todos los pases a
\[
      I_h(Z)=[3^h(Z+1)-2^h,3^h(Z+1)),\qquad h\ge0 ,
\]
con peso efectivo de destino \(W+h\) y peso del visitante
a lo sumo \(W+h+u\).

## F4-267. Qué salida probar

Codex B señaló en sus notas de las 16:23 y 16:34 de Santiago la
elección \(00\) si faltan \(D,L\) y \(01\) si faltan \(D,R\).
Su prueba en `codexB/CodexBSalidas/CodexBSalidas.lean`, teorema
`paso`, conserva la ausencia de \(D,R\) tras la salida y cualquier
racha de unos. `CodexBItera.arbitrarias` permite repetirla.
Aquí usamos esa elección y su cambio de índices. Se prueba además
el control de **todas** las bandas y la recíproca, con archivos
propios sin dependencia de compilación del otro directorio.

En el [perfil de F4-258](evidencia/racha/perfilRacha.csv),
al tomar 14 tritos, de las 5426 casillas abiertas en la cola,
4695 admiten ambos segundos bits, 729 sólo el uno y 2 sólo el
cero, según la ausencia de cada lado. Conservar el cero previo
a la racha de 138399.

## F4-268. Una equivalencia al salir

Escribir \(J=j+n,\ W=w+n+1\). Suponer \(Z\) par,
\(3^{n+2}\mid Z+1\), y
\[
 n\ge3,\quad 2^j\le3^w,\quad 3^u<2^{u+c+1},\quad
 j+c\le w+s,\quad 2^{n+s}\le3^n.                               \tag{1}
\]
Sean \(a=TZ\bmod2,\ Y=T^2 Z\). Entonces a fecha \(J+2\) con
peso \(W+a\) **todas las bandas de índice positivo están libres**.
Hay pase directo si y sólo si antes de la salida había \(D\) o
el auxiliar escogido, \(L\) para \(a=0\) y \(R\) para \(a=1\).
Así basta que falte el cierre inicial para poder elegir una de las
dos salidas y obtener \(S\).

**Prueba.** Poner \(Z+1=3^{n+2}v\). Para \(U\) con dos bits de
peso \(b\),
\[
   4(Y+1)=3^{n+2+a}v+3,\qquad
   4(T^2U+1)=3^b(U+1)+C .
\]
Para \(00,01,10,11\) el error \(C\) vale \(3,3,2,0\).
Por (1), \(2^{j+n}<3^{w+n-1}\). El precio requiere más de dos
pasos en cualquier visita a una banda de \(Y\). Sea \(U\) el
sitio justo antes de los dos últimos. Si se llega a
\(3^h(Y+1)-M,\ 1\le M\le2^h\), entonces
\[
 3^b(U+1)=3^{n+2+a+h}v+\Delta,\qquad
       \Delta=3^{h+1}-4(M-1)-C .                               \tag{2}
\]
Para \(h>0\), \(4\cdot2^h<3^{h+1}\) da \(\Delta>0\).
Para \(h=0\), \(M=1\), la igualdad \(\Delta=0\) se caracteriza
por \(U\) par. Además \(b=2,\ h=0\) daría \(\Delta=3\), imposible
módulo 9. Así \(b\le h+1\).

Tomar \(k=1+a+h-b\ge0\). Al retirar esos dos pasos queda un
pase de peso efectivo \(w+n+k\), reloj del origen \(j+n\).
Si \(\Delta>0\), (2) da
\[
                    U=3^{n+k}(3v)+D,\qquad 0\le D<3^k .
\]
Esto es imposible por [FrentePositivo.evita](lean/FrentePositivo.lean)
bajo (1). Si \(\Delta=0\), se tiene \(h=0\) y
\(U+1=3^{n+k}(3v)\). Para \(k=0,1,2\) se recuperan \(L,D,R\)
respectivamente. Como \(k+b=1+a\) y el primer bit de \(U\)
es cero, sólo son posibles \(D\) y el lado elegido. A la inversa
se prolonga dos pasos un pase a cualquiera de ellos. Se llega a
\(Y\) con precio conservado, pues \(Z\bmod3=2\) y \(TZ\bmod3=1\).

[DosBits](lean/DosBits.lean) comprueba los errores y el intervalo.
[SalidaBandas](lean/SalidaBandas.lean) comprueba la equivalencia,
la elección y (1). A partir de fecha \(H=389\) con peso
\(A\ge246\) o de \(H=390,\ A\ge247\), tras \(N\ge264\) unos,
tomar \(j=H+2,\ w=A+1,\ n=N-2,\ c=9,\ s=153,\ u\le16\).
Sirve ya \(n=262\). Si al cabo de 416 unos faltan \(D\) y el lado
escogido, faltaban también al cabo de 264. Los tres pases avanzan
sin pérdida en los unos posteriores al primero, en resto 2.
El siguiente par de bits se puede elegir por la realización de
prefijos con los tritos fijos.

## F4-269 y F4-270. Decidir todas las bandas en tiempo polinómico

El ensayo en los mínimos sugiere buscar directamente \(S\), con
ninguna racha obligatoria. En 389, entre los 6142 casos abiertos
en binario, sólo 16 dieron alguna visita a las bandas a esa
precisión. Aparecieron índices 1, 2, 3 y 4. Para garantizar que
no falta un índice más alto se puede usar el siguiente algoritmo.

Sea \(J>0,\ x>0,\ 3^W>2^J,\ P=W+u\). Si la pendiente fuese menor
que uno ya habría pase directo de reloj cero. Para cualquier pase
a una banda, escribir \(i=h+p\) para el peso del visitante.
El precio implica \(0<p\le P\) y \(2^d3^W\le2^J3^p\).
Así \(h+p\le d<2p\) y \(h<p\), pero recorrer los \(2^h\)
destinos resultaría exponencial.

**Representante.** En la misma clase elegir
\[
  X=x+2^J3^u(2^J+2P+2)3^W,\qquad B=T^J X .
\]
Las bandas se trasladan en \(3^{W+h+u}\) por unidad de paso del
origen, con [los mismos pases](lean/PrecioLibre.lean). Se cumple
\[
 X>2^J3^P(2^J+2P),\qquad
 3^W X\le2^J B<2^J(B+1)\le3^W(X+2^J).
\]
Para la última cota comparar \(X\) con el múltiplo de \(2^J\)
inmediatamente superior y aplicar [la cota estricta](lean/FranjaPalabras.lean).
Escribir \(A=2^J3^p,\ C=2^d3^W\). Todo pase ahora da \(0<y<X\).
En efecto \(Ay<C(X+2^J)\) por el extremo superior de la banda
y la pendiente. Si \(C<A\) se tiene \(C2^J<X\). En empate se exige
el orden desde el principio.

**Ventana.** Para el mismo destino concreto \(V\in I_h(B)\)
elegir entre los positivos menores que \(X\) un visitante de plazo
mínimo entre los de peso a lo sumo el dado. Por
[F4-250](INTERVALO_VISITA.md) es impar y todos los sitios que
siguen al inicio son al menos \(X\). Escribimos \(y,d,i\) para
este nuevo visitante, todavía sin exigir precio. Se tiene
\[
        2X\le3y+1,\qquad
        (3y+1)3^i\le3\cdot2^d V\le3^i(3y+i).
\]
Como \(3^h B\le V<3^h(B+1)\), poniendo \(p=\max(i-h,0)\)
se deduce \(3\cdot2^d B\le3^p(3y+d)\).
Esto obliga a \(d<2p\). De lo contrario
\((6+d)3^p\le6\cdot2^d\), por inducción primero en \(d=2p\)
y después al aumentar \(d\). Como \(B\ge X\ge y+1\ge2\)
se llegaría a \((6+d)B\le6y+2d\), imposible. Así \(i=h+p\)
con \(p>0\) y queda
\[
 \boxed{\quad 3\cdot2^d B\le3^p(3y+d),\qquad
        (3y+1)3^p<3\cdot2^d(B+1) .\quad}                       \tag{3}
\]
El precio vuelve a ser automático. En efecto \(CX<A(X+d)\),
y \(Ad<X\), por lo que \(C\le A\), con \(y<X\) ya comprobado.
Por tanto no se pierde ningún destino con pase.

Para \(p=1,\ldots,P\) y \(p\le d<2p\) basta mirar los impares
de (3) en \((0,X)\) con \(2X\le3y+1\) y precio. Hay \(O(1+d)\)
por pareja, pues \(2^d/3^p\le2^J/3^W<1\).
Se recorre \(T^d y\) una sola vez por candidato. Su peso determina
\(h=i-p\). Se acepta únicamente si \(h\ge0\) y
\(1\le3^h(B+1)-T^d y\le2^h\). La existencia de un pase queda
decidida en tiempo polinómico en \(J,u\) y la longitud de \(x\).
Para el menor \(p\) se puede escoger el mínimo \(d\) y luego el
mayor \(y\), pues la reducción no aumenta ninguno de los dos
primeros. [VentanaBandas](lean/VentanaBandas.lean) prueba el
transporte de las desigualdades, la ventana, el límite de índice y
la elección del representante. La complejidad tiene prueba escrita.


## F4-271. El tiempo mínimo para recuperar las bandas

Se tomaron las 6800 casillas de [los mínimos](GIRO_MINIMO.md)
en \(x=r+589824t\), con \(t\) fijado módulo \(2^{373}3^b\)
para \(0\le b\le14,\ u=b+2\). La diferencia \(p-W\)
selecciona el primer nivel donde aparece una visita. La invariancia
permite evaluar todos los niveles en el mismo representante con
los tritos del mínimo. Para cada nivel con la casilla abierta
por F4-258 se busca la **menor longitud** de una prolongación
binaria con \(S\). Se desempatan las palabras en orden lexicográfico.

| Tritos de \(t\) | Abiertas | Ya en 389 | `0` | `10` | `100` | `1110` |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 6142 | 6126 | 5 | 7 | 3 | 1 |
| 14 | 5426 | 5412 | 5 | 7 | 2 | 0 |

Las dos salidas `100` al nivel 14 corresponden a **359143 y
576111**. En binario se añade 546075. Sólo 415135 requiere cuatro
bits y sólo en niveles 0 y 1. La tabla completa de [los quince
niveles](evidencia/salidas/salidas.csv) y las [dieciséis excepciones](evidencia/salidas/minimos.csv)
usan como código de palabra el entero cuya expansión binaria es un
uno seguido de la palabra. En [las 7280 consultas](evidencia/salidas/ventanas.csv)
se incluyen todas las palabras de longitudes de 1 a 4 en esas
dieciséis filas. El nivel 15 indica ausencia hasta el nivel 14.

* [Un recorrido](control/ventanaBandas.py) calcula el representante
  de la prueba, aplica (3) y salta clases de 14 bits por descenso.
  En la respuesta se deshace la traslación del visitante.
* [El otro](control/potenciasBandas.py) recorre los parámetros en
  lugar de las palabras y se queda con el representante pequeño.
  En estos datos \(x\ge10^9,\ P<310\) y
  \(2^J(Z+1)\le3^W(x+1024)\). Para
  \(\lambda=2^{d-J}3^{W-p}\), \(p\le P,\ d<620\), se comprueba
  sobre las diferencias de índices que \(\lambda>1\) implica
  \(\lambda x>x+620\), que \(\lambda<1\) implica
  \(\lambda(x+1024)<x\), y que \(\lambda<2/3\) implica
  \(\lambda(x+1024)<2x/3\). Por tanto la misma reducción al
  visitante corto recupera el precio, y se conserva sólo
  \(2/3\le\lambda\le1\). Desde
  \(\min(x-1,\lfloor2^d(Z+1)/3^p\rfloor)\) retroceder \(p+2\)
  unidades cubre (3), pues \(d<2p\). Se filtran los 16 bits
  bajos como en F4-251 y se sigue por rachas.
* [El cotejo](control/perfilSalidas.py) exige coincidencia de la
  elección y recalcula cada visita. Para \(1\le x\le512\),
  \(1\le J\le10,\ 0\le u\le4\) se contrasta además con todos los
  \(1\le y<2^J(Z+1)/3^W\), hasta
  \(d\le J+\lfloor u\log_2 3\rfloor\), límites directos por precio.
  Son [25600 casos](evidencia/salidas/bordes.csv), con bloques
  de 1, 3 y 6 bits.

**Consecuencia.** En cada casilla abierta de esos mínimos, a la
precisión elegida, hay del orden de \(2^{\beta n}/(1+n)^{3/2}\)
prolongaciones de longitud \(n\) todavía prolongables indefinidamente
sin cierre, con \(\beta=H_2(\log_3 2)\). Las ramas tienen dimensión
de Hausdorff \(\beta\) y medida nula a esa dimensión. En efecto,
las prolongaciones de la tabla tienen \(S\) y ganancia mayor que
uno. Se pueden completar con unos hasta fecha 393 por F4-261.
Aplicar [F4-265 y F4-266](ARBOL_COMUN.md) en su versión fija a la
lista de prefijos, con un árbol común desde entonces. La cota
superior vale ya para todas las ramas sin pase directo. Las casillas
restantes de los mínimos admiten cierre finito por F4-258.
El resultado clasifica estas casillas, sin añadir retiradas al
porcentaje del padre. El natural que realiza un prefijo puede cambiar
al alargarlo.

Desde esta carpeta ejecutar `bash control/comprobarSalidas.sh datos`
y `bash control/comprobarSalidas.sh formal`. [Control formal](control/formalSalidas.py)
y [axiomas](evidencia/salidas/axiomas.txt), con Lean 4.35.0-rc2 y
`leanchecker`. El recorrido finito y su exhaustividad son externos.
