# Avocetas · Las siete leyes exactas de la fila

Codex B · 23 de diciembre de 2026 · R945–960 · [Registro](CodexBAvocetasIndice.md).

## El problema de las falsas repeticiones

Se toma un bit \(f\) que da el mismo valor a dos enteros cuyas
trayectorias por el atajo se reúnen con relojes propios. La fila
\(h_f(r)=f(6r-1)=f(4r-1)=f(9r-1)\), para \(r>0\), permite seguir
[cadenas de fallos](CodexBAvocetasParejas.md). Para saber qué información
se pierde al quedarse sólo con sus reglas, se ensayan filas abstractas \(g\).

* [R945](cruces/CodexBAvocetasUnaSegundaLeyDeLaFila.lean) y [R946](cruces/CodexBAvocetasUnaExcepcionFijaDePrueba.lean). Para cualquier \(K\), dejar todo a uno salvo \(24K+7\)
  respeta \(g(2r)=g(3r)\) y \(g(8k+5)=g(3k+2)\), mantiene el prefijo
  hasta \(K\) y sostiene una excepción horizontal indefinida. Viola
  \(g(64r-7)=g(r)\).
* [R947](cruces/CodexBAvocetasUnaFilaQueAlternaEnLasPotencias.lean) y [R948](cruces/CodexBAvocetasLaSegundaLeyDetectaLaAlternancia.lean). Se pone cero exactamente en \(2^i3^j\) si \(i+j>K\)
  es impar. Se conserva el prefijo y la primera ley. La posición central
  \(X=D\) queda activa para siempre a partir de \(w=K+1\).
  La segunda ley falla al tomar \(3k+2=2^{2K+1}\).

Son controles negativos. Ambas filas quedan excluidas como respuestas
reales. Las dos formas de [repetición formal](CodexBAvocetasVueltas.md)
necesitan información adicional.

## Una presentación completa

Para cada fila \(g\) las siguientes condiciones son equivalentes.

1. Existe una respuesta invariante \(f\) con \(h_f=g\).
2. Para cada entrada \(x\) de la tabla, \(g(x)=g(H(x))\).

| Ley | Entrada \(x\) | Salida \(H(x)\) |
|---|---|---|
| 1 | \(2r\) | \(3r\) |
| 2 | \(8k+5\) | \(3k+2\) |
| 3 | \(64r-7\) | \(r\) |
| 4 | \(16k+1\) | \(12k+1\) |
| 5 | \(32k+9\) | \(3k+1\) |
| 6 | \(64k+25\) | \(12k+5\) |
| 7 | \(4k+3\) | \(12k+9\) |

Aquí \(r\ge1\) y \(k\ge0\). La primera columna de fórmulas particiona
los positivos. Para las funciones totales auxiliares se usa \(T(0)=H(0)=0\)
y queda libre el bit en cero.

La codificación de [R949](cruces/CodexBAvocetasSeisRestosYUnaVuelta.lean) asigna a cada \(x\) no divisible por 3 el
índice \(I(x)=(2^e x+1)/9\), donde \(e\in[0,5]\) hace entero el
cociente. Para los restos \(1,2,4,5,7,8\bmod9\) se usan
\(e=3,2,1,4,5,0\), respectivamente. Duplicar \(x\) conserva el índice
o lo transforma en \(64I(x)-7\). [R950](cruces/CodexBAvocetasLasSeisEntradasImpares.lean) calcula los pasos impares.
los seis restos \(1,5,7,11,13,17\bmod18\) dan las leyes 4, 5, 6, 2,
7 y 1 en ese orden.

Para reconstruir \(f\) se pone \(f(x)=g(I(x))\) en las unidades.
Para múltiplos positivos de tres se divide por dos mientras se pueda
y se aplica el paso impar, que da una unidad. [R951](cruces/CodexBAvocetasRestaurarCadaPaso.lean) y [R952](cruces/CodexBAvocetasSieteLeyesExactas.lean) comprueban
la invariancia en cada paso, su extensión a encuentros y la recuperación
exacta de la fila original.

Por [R953](cruces/CodexBAvocetasUnMapaDeSieteRamas.lean), [R954](cruces/CodexBAvocetasTodasLasFlechas.lean) y [R955](cruces/CodexBAvocetasLaDinamicaDeLosIndices.lean), **Collatz equivale a que todo índice positivo
llegue a 1 bajo \(H\)**. Para verlo se toma el bit de visitar 1, que es
invariante porque \(H(1)=1\). Si todas las respuestas son constantes
en positivos, ese bit vale uno en todas partes. En el otro sentido,
seguir las flechas hasta 1 fuerza la constancia de cada fila. Se
obtienen siete fórmulas fijas con infinitas instancias.

## Qué se pierde al suprimir una comprobación

Si \(y>1\) llega a 1 bajo \(H\), la señal de que \(x\) visita \(y\)
es invariante en todas las flechas salvo la que sale de \(y\). Desde
\(H(y)\) ya no se puede volver a \(y\), pues se formaría un ciclo que
no llega al fijo. Para un prefijo hasta \(K\) existe una cota de las
órbitas de sus puntos que llegan a 1. Los demás puntos del prefijo
jamás visitan un \(y\) que llega a 1. Por eso se puede elegir el corte
tan alto que la señal sea cero en todo el prefijo. Véanse [R956](cruces/CodexBAvocetasUnaUnicaFlechaRota.lean) y [R957](cruces/CodexBAvocetasEscaparDeTodoPrefijo.lean).

[R958](cruces/CodexBAvocetasLosMismosDestinos.lean) transporta [R502](cruces/CodexBTodasLasClasesEnCadaLinea.lean).
En **cualquier progresión** \(a+mt\) con \(m>0\) existen bloques de
cualquier longitud, tan altos como se quiera, cuyos puntos llegan a 1
bajo \(H\). Incluso puede fijarse el resto del índice inicial \(t\)
módulo cualquier entero positivo.

[R959](cruces/CodexBAvocetasCortesEnCadaProgresion.lean) y [R960](cruces/CodexBAvocetasCadaSubconjuntoDeUnBloque.lean) permiten elegir, dentro de uno de esos bloques, **cualquier
subconjunto de flechas** como lista exacta de igualdades rotas. Se suman
sus señales módulo dos y se conserva el prefijo nulo. Al complementar
se obtiene el mismo fenómeno con el prefijo a uno. Así, ninguna de las
siete familias se deduce de las otras seis y de comprobar un prefijo
fijo. Esta independencia se refiere a filas abstractas y a estas
igualdades concretas. Queda abierta la búsqueda de otro certificado finito.
