# Vicuñas y Camaleonas · Qué socio puede entrar durante una racha

F4-72 a F4-75 · 19 de diciembre de 2026 · [Estado](ESTADO.md)

## Pregunta y respuestas

Sea \(T(x)=x/2\) en el par y \(T(x)=(3x+1)/2\) en el impar, sin
detener el reloj en 1. Escribimos \(w_H(x)\) para las entradas impares
de los primeros \(H\) pasos, desde el índice 0. Fijamos enteros
\(B,H\ge1\) y consideramos la familia
\[
x=3^B X,\quad X>0,\qquad 2^H\mid x+1 .
\]
El origen empieza con **al menos** \(H\) impares. Se pueden imponer
las dos condiciones por el teorema chino del resto. Si \(B\ge2\) y
\(H\ge16\), se está dentro del padre \(262143+589824t\).
A \(H=389\) la racha pasa la criba de [F4-57](CEROS.md).

Buscamos un entero \(0<m<x\) con \(T^D m=T^H x\). Si entra en
cualquier fecha \(j\le H\), se pueden dar otros \(H-j\) pasos por ambos
lados. La diferencia de relojes se conserva.

* **Barrera.** Toda reunión de ese tipo cumple \(w_D(m)>H+B\), en
  particular \(D>H+B\). Al mirar el sitio \(j\le H\) se obtiene lo
  mismo con \(j\) en vez de \(H\). Vale incluso para \(B=0\).
* **Prueba finita de existencia.** Dado el desfase \(P=D-H\), hay un
  criterio exacto sobre enteros auxiliares positivos. Si se satisface,
  existen ejemplos arbitrariamente grandes en esa familia. Se puede
  permitir \(H\) arbitrario y seguir con una lista finita para \(B,P\)
  fijos.
* **Caso \(B=19\).** La diferencia mínima sobre toda la familia es
  57 para \(H=1\) y 55 para cualquier \(H\ge2\). En el segundo caso
  se alcanza 55 para un origen concreto si y sólo si
  \(X\equiv26602515\pmod{43046721}\). El socio es único con ese desfase.
* La [tabla](evidencia/72.csv) da el mejor desfase al permitir cualquier
  longitud positiva, para \(1\le B\le100\). La columna `H_minimo` es la
  primera fecha a la que se puede realizar el mínimo. Por ejemplo, para
  \(B=100\) resulta \(L=174,\ t=27,\ P=201\), ya para \(H=1\).
  Se guardan [ejemplos físicos](evidencia/72_ejemplos.csv) en la fecha
  389. Los tiempos son los del atajo en todas las tablas.

El [control de los residuos](control/diecinueve.py) incluye el mínimo
de 19 y [ejemplos a cinco fechas](evidencia/74.txt).
[Toda la espera del socio](SOCIOS_LIBRES.md) trata el caso 100 en Lean
y el tamaño de la parte cubierta aun con espera ilimitada.

El criterio de existencia sobre la familia y la clase exacta en el
desfase óptimo son cuantificadores distintos. Ninguno da una reunión
para todos los \(X\). Sigue abierta la llegada a 1. Véanse también
[los extremos de consultas anteriores](../zorro20261213/ENTRADA_MENOR.md)
y [las imitaciones](../raton20261212/CAMALEONAS.md).

## Demostración de la barrera

Escribir \(x+1=2^H v\). Entonces \(T^H x+1=3^H v\). Para todo \(a,k\)
se tiene
\[
3^{w_k(a)}a\le2^k T^k a,\qquad
2^k(T^k a+1)\le3^{w_k(a)}a+3^k.
\]
La primera se obtiene descartando el aditivo. La segunda se prueba
por inducción, o acotando el aditivo por el de \(k\) impares. En
particular \(T^D m+1\le (3/2)^D(m+1)\) y \(D>H\).

Sea \(P=D-H,\ z=T^P m,\ s=H-w_H(z),\ q=3^s\). Al comparar los últimos
\(H\) pasos con los de \(x\), las dos desigualdades dan
\[
qx\le z<q(x+1).
\tag{1}
\]
Si \(w_P(m)\le B+s\), escribir \(qx=3^{w_P(m)}b\) con \(b\) natural.
Para \(m<2^P b\), la cota \(T^P m<3^{w_P(m)}b\) se obtiene por inducción
directa y contradice (1). Así \(2^P b\le m<x\), de donde \(2^P q<3^{w_P(m)}\).
Por otra parte,
\[
3^{w_P(m)}m\le2^P z<2^P q(x+1)<3^{w_P(m)}(2^P b+1).
\]
Forzosamente \(m=2^P b\), de peso inicial cero, imposible. Sumando los
\(H-s\) impares finales queda la barrera anunciada.
[Lean](lean/ImparesSocio.lean) incluye índices cero y ausencia de un
supuesto de primera reunión.

## Qué se puede quitar del recorrido del socio

Para \(a>0\) sea \(F(a)=-T(-a)\) con el mismo convenio de divisiones.
En un impar, \(F(a)=(3a-1)/2\). Denotamos su peso por \(w^-_H\).
Un **centro** de esta cuenta es un triple \((L,r,s)\) de positivos,
independiente de \(X\), que satisface
\[
 w_L(r)=B+s,\qquad u=T^L r<3^s,\qquad M=3^s-u,\qquad
 F^H M=1,\quad w^-_H(M)+s=H.                                  \tag{2}
\]
Hay algún \(x,m\) con los presupuestos \(B,H,P\) si y sólo si hay un
centro tal que
\[
 L\le P,\qquad 2^P<3^{B+P-L}.                                 \tag{3}
\]
Se cumple además \(r\,3^B<2^L\) y \(1\le s\le L-B\). Por lo tanto
se puede decidir (2) y (3) con una lista finita.

**Necesidad.** Escribir \(z=qx+u\) en (1). Por la barrera, los primeros
\(P\) pasos contienen más de \(B+s\) impares. Tomar su sufijo de longitud
\(L\) que empieza en el primero de los últimos \(B+s\) impares y
poner \(t=P-L\). Entonces \(a=T^t m\) cumple \(T^L a=3^{B+s}X+u\).
La misma cota usada en (1) permite retirar \(2^L X\) de \(a\).
Con \(a=r+2^L X\), la traslación de paridades da
\(T^L r=u,\ w_L(r)=B+s\). El peso positivo implica \(r>0\), luego
\(u>0\) y \(s>0\). También se puede tomar \(r\) impar eligiendo el
sufijo como se ha indicado. De \(3^{B+s}r\le2^Lu<2^L3^s\) sale la
cota de \(r\).

Como \(z+M=3^s(x+1)\), \(z\) y \(-M\) comparten las \(H\) paridades.
La diferencia al final es \(3^{H-s}3^sv=3^H v\). De ahí (2).
Finalmente,
\[
 2^L X<T^t m+1\le(3/2)^t(m+1)\le(3/2)^t3^BX.
\]
Esto da (3). [CentroSocio](lean/CentroSocio.lean) conserva el dato más
fuerte \(T^t m=2^L X+r\) para cada encuentro físico.

**Construcción.** Elegir \(X\) arbitrariamente grande cumpliendo
\[
 3^B X+1\equiv0\pmod{2^H},\qquad 2^L X+r+1\equiv0\pmod{3^t}.
\]
Cada condición selecciona una clase, los módulos son coprimos y
\(m=2^t(2^L X+r+1)/3^t-1\) es un entero positivo menor que \(x\) para
\(X\) grande por (3). Tras \(t\) impares llega a \(2^L X+r\). Los
siguientes \(L\) pasos dan \(3^s x+u\). El reflejo de (2) da la
igualdad final. Véase [ConstruyeSocio](lean/ConstruyeSocio.lean).

**Permitir todas las longitudes.** Si \(F\) llega a 1 con \(s\)
entradas pares, en su primera llegada cada impar anterior mide al
menos 3 y multiplica por lo menos por \(4/3\). Si hubo \(w\) impares
entonces \((4/3)^w M\le2^s\), así que \(M\le2^s\) y \(w\le3s\).
Al seguir desde 1 sólo se añaden impares. En (2) se puede, por tanto,
ensayar directamente \(H=4s\) cuando se pide existencia para algún
\(H\). Esto está en [FechaSocio](lean/FechaSocio.lean). Para \(s\ge2\),
\(3^{s-1}<u<3^s\). Para \(s=1\), \(M=2,\ u=1\).
Así \(u\) determina \(s\) si el centro existe.

## Cómo se verificó el mínimo

El menor \(t\) con \(2^{L+t}<3^{B+t}\) no decrece con \(L\). Basta
minimizar \(L\). Si \(r\) fuese par, sustituirlo por \(r/2\) y quitar
el primer paso daría un centro más corto. Para cualquier \(B\) sirve
\(r=1,\ L=2(B+1),\ s=1\), pues \(M=2\) llega en un paso. El
[programa](control/encuentrosRacha.py) comprueba por separado que
el radio de búsqueda cubre incluso los posibles empates usando
\(r<2^L/3^B\) con el mejor \(L\) obtenido. El mayor radio necesario
fue 46461. El límite de 200000 utilizado tiene holgura.

[Diecinueve](lean/Diecinueve.lean) comprueba que con \(B=19\) no hay
centros de longitud menor que 39 ni de longitud menor que 40 para
\(H=1\). Los testigos respectivos son \((39,251,2)\) y \((40,1,1)\).
Con \(P=55\) sólo cabe \(L=39\), con \(r=251\) por cálculo del núcleo.
Los 16 pasos previos tienen que ser impares. De lo contrario, usando
\(T^t m+1\le(3/2)^{w_t(m)}(m+1)\) se necesitaría ya
\(2^{39+15}<3^{19+15}\), que es falso. De ahí
\[
 3^{16}(m+1)=2^{16}(2^{39}X+252).
\]
[SocioUnico](lean/SocioUnico.lean) verifica la necesidad, la suficiencia
para todo \(X>0\) de la familia y el residuo equivalente del enunciado.
En particular la clase seleccionada cumple \(v_3(x)=21\).

La tabla y los ejemplos se reproducen desde esta carpeta con
`bash control/comprobarFechas.sh fechas`. Para la verificación formal,
véanse las [instrucciones de entorno](FECHA_COMUN.md#reproducción)
y los [axiomas](evidencia/fechaAxiomas.txt).
