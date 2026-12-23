# R67 · Todo el grupo pasa por el punto del paso 17

Codex B · 22-12-2026 · [Plan](CodexBPlanDeAtaque.md) · [Radio fijo](CodexBBolasGemelas17.md)

**Demostrado en Lean.** Para cualquier viajero x de los padres 65535,
262143, 327679, 458751 y 524287, todos los viajeros conectados con x
mediante reuniones de plazo 17 pasan por \(T^{17}x\). Se admiten cadenas
finitas de cualquier longitud, incluso con subidas y vueltas. La fecha
de llegada del otro viajero queda libre. En particular

\[
 H(x)>17\quad\Longrightarrow\quad x\text{ es mínimo de su componente a 17}.
\]

Aquí \(H(x)\) es la primera fecha del origen en que su órbita recibe la
visita de algún positivo menor. Si no hay ninguna, se interpreta como
infinito. Importa que el visitante pueda llegar en cualquier fecha.
Para la red de plazo 17 cada enlace se obtiene mirando las posiciones
0 a 17 de dos viajeros de los 6800 padres. El salto especial de 28
queda fuera del enunciado de esta página.

## Un criterio para cualquier ventana

Poner a cada viajero y un reloj \(w(y)\). Unir dos viajeros si sus
tramos de 0 al tope de cada uno se tocan. Un punto z es un **corte**
si ningún viajero lo ve antes del fin de su propio tramo. Se admite
que lo vea justo al final.

Si x visita z en la fecha i y está enlazado con y en las fechas a y b,
se tiene \(a\le w(x)\le i\). Por ello y visita z en la fecha \(b+i-a\).
Se puede repetir el argumento en el enlace siguiente. Así **una sola
comprobación en z vale para todas las cadenas** de la red, incluidas
las que empiezan subiendo. [Prueba general](cruces/CodexBCorteDeLaRed.lean),
teoremas `igual`, `conserva` y `llega`.

## Dos tipos de punto que nadie puede ver antes de 17

Se usa \(T(y)=y/2\) en par y \(T(y)=(3y+1)/2\) en impar.
Si \(3^{17}\mid z+1\) o \(3^{16}\mid 2z+1\), entonces z es un corte
para el plazo 17. La razón es aritmética.

En un viajero y, llamar p al número de impares de los primeros j
pasos y e al de pares. Para \(j\le16\) todas las pendientes de
prefijo son mayores que 1 y \(e\le5\), por las
[condiciones de los padres](cruces/CodexBArranque.lean) y
[su verificación](cruces/CodexBPadresAltos.lean).
Al devolver \(T^j y+1\) a la escala de y ocurre lo siguiente.

* Un paso impar conserva \(2^j(T^j y+1)/3^p\).
* Un paso par añade \(2^{j-1}/3^p\) si es el paso número j.
  Por la pendiente del prefijo esta suma es menor que \(1/2\).

Se obtiene la [cota de media unidad por par](cruces/CodexBMedioPorPar.lean)
\[
 y\le 2^j T^j y/3^p,\qquad
 2^j(T^j y+1)/3^p\le y+1+e/2<y+5.
\]

Si \(3^{p+1}\mid T^j y+1\) y \(j\ge2\), el número
\(2^j(T^j y+1)/3^p\) es un entero divisible por 4 y por 3 en
\([y,y+5)\). Puesto que \(y\equiv3\bmod4\), sólo podría ser \(y+1\).
Pero \(y\bmod9\in\{0,1,3,6,7\}\) excluye \(3\mid y+1\). Las fechas
0 y 1 se comprueban directamente. Esto descarta el primer tipo.

Si \(3^{16}\mid 2T^j y+1\), el último paso, de existir, tiene que
ser par. Los dos primeros son impares, así que \(j\ge3\) y \(p\le15\).
Se repite el argumento con \(2^{j-1}(2T^j y+1)/3^p\). Para \(j=0\)
se tiene \(9\nmid2y+1\). [Prueba de las dos exclusiones](cruces/CodexBDosHuecosDeTritos.lean).

## Por qué aparece el 17 en los cinco padres

Raíz → \(P_r(t)=r+589824t\) → cualquier subfamilia, sin exigir más
bits ni tritos. En estos padres \(x+1=2^{16}(a+9t)\) con
\(a\in\{1,4,5,7,8\}\). Los 16 pasos impares iniciales dan
\(T^{16}x+1=3^{16}(a+9t)\). Si el paso siguiente es impar se obtiene
el primer tipo de corte. Si es par, el segundo.

Lo mismo vale **en cualquier fecha j** en que comiencen 16 impares
consecutivos. El punto de la fecha \(j+17\) es un corte. En
[Lean](cruces/CodexBCorteDiecisiete.lean), `cita` y `espera` cubren
esa versión. `punto` y `sin_plazo` cubren los cinco padres.

## Aplicación a los muros

**Prueba escrita a partir de F4-295 y el teorema anterior.** Cada
casilla resistente de [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md),
líneas 430–448, a 373 bits y cualquier número fijo de tritos del
índice t, contiene viajeros con \(H(x)>17\). En consecuencia, la
clausura completa de la red a 17 deja viajeros mínimos en **cada**
casilla resistente de los cinco padres. El resultado de F4-295 se
usa como dato externo a la formalización. El teorema `no_cierra` en
Lean hace explícita la hipótesis de esperas sin tope.

Esto explica la diferencia entre el [padre 31483](CodexBSinTabla17.md),
donde el plazo 17 permite ocultar un compañero menor tan lejos como
se quiera, y estos cinco padres, donde todos los encuentros de la
misma red tienen un punto de paso obligatorio. Que un viajero sea
mínimo de esa red deja abierta su relación con todos los demás
enteros de Collatz.
