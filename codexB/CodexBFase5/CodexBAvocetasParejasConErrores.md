# Avocetas · Cuánto puede fallar una pareja fija

Codex B · 23 de diciembre de 2026 · R961–966 · [Dos parejas](CodexBAvocetasParejas.md).

Se mantienen los índices \(1\le x\le 2D,\ D=3^w\), las entradas
\(4(x+jD)-1,\ j=0,1,2,3\), y los relojes propios entre 0 y \(q\).
Sea \(F\) la cantidad de columnas sin reunión de la primera pareja
a ese plazo. También vale el resultado si se cuenta la columna
cuando falla una o ambas parejas fijas.

**Para cualquier entero fijo \(K\ge0\), Collatz equivale a que, para
alturas \(w\) arbitrariamente grandes, exista un plazo \(q\) con**

\[
                         F^5\le K^5D^4 .
\]

En caso de fallo de Collatz, para todo \(K\) fijo y a partir de cierta
altura, ya habría más de \(K D^{4/5}\) primeras parejas que nunca se
reúnen. Importa el orden de los cuantificadores. No se permite elegir
un \(K\) que crezca con el nivel. Esta versión de [R922](CodexBAvocetasTolerancia.md)
usa una sola altura y no requiere hipótesis de matrices externas.

## Cómo se transfiere el recuento

Sea \(f\) una respuesta invariante y \(h(r)=f(6r-1)\). Una comparación
rota en \(z\) significa \(h(z)\ne h(z+D)\). Se cuenta una vez por inicio
\(1\le z\le 2D\). Llamemos \(R_D\) al conjunto de estos inicios.

[R961](cruces/CodexBAvocetasLasComparacionesRotas.lean) y [R962](cruces/CodexBAvocetasElRastroDeUnFallo.lean). Desde \(1\le r\le3D\) se puede elegir \(2y\equiv r\bmod D\)
en los dos primeros pisos. Si no hay comparación rota en ese resto, la
sustitución conserva el bit y se pasa a \(3y\) por \(h(2y)=h(3y)\).
Tras \(i\) pasos la posición \(r_i\) cumple
\(2^i r_i\equiv3^i r\bmod D\). Si \(3^k r\equiv3^k r'\bmod D\)
y las respuestas son diferentes, uno de los dos recorridos encuentra
una comparación rota en algún paso \(0\le i\le k\), incluido el extremo.

[R963](cruces/CodexBAvocetasCuatroPasosDelIndice.lean). Fijar \(P=3^n,\ D=81P\). Para las unidades \(0<x<27P\) que
cambian de bit al pasar a \(x+9P\), los [índices](CodexBAvocetasSiete.md)
\(r=I(x)\) y \(r'=I(x+9P)=r+2^e P\) están en los tres primeros pisos
y coinciden módulo \(P\). Se aplica lo anterior con \(k=4\).

[R964](cruces/CodexBAvocetasLaClaveDeUnCambio.lean). A cada cambio se le puede asignar una clave
\((\lfloor x/P\rfloor,e,i,z)\). Se tienen 27 pisos, seis exponentes,
cinco instantes y \(z\in R_D\). Si dos claves son iguales, los índices
tocados por la comparación coinciden módulo \(P\) al cancelar
\(3^i\) en la congruencia módulo \(81P\). Entonces también los índices
iniciales, y por \(2^e x+1=9I(x)\), las unidades iniciales son iguales
módulo \(P\). El piso identifica la unidad.

[R965](cruces/CodexBAvocetasOchocientasDiezClaves.lean). Hay a lo sumo \(810\,|R_D|\) cambios de las unidades. La cota de
[la minoría](CodexBAvocetasTritos.md) da como máximo
\(10530(n+1)|R_D|\) bits minoritarios entre las entradas de resto 1
módulo 3 menores que \(9P\). El [crecimiento de cada bit presente](CodexBAvocetasBorde.md)
y R920 absorben el factor lineal y las constantes.

[R966](cruces/CodexBAvocetasDosParejasConTolerancia.lean). Con \(f\) igual a la marca de 1, cada comparación rota impide
la reunión real de su primera pareja, para cualquier plazo. La otra
dirección usa la resolución completa de R927. Falta una cota superior
suficiente para \(F\) a alturas sin límite.
