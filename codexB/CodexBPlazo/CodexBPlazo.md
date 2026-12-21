# Codex B · Los 102000 primeros se conservan al permitir tritos adicionales

20 de diciembre de 2026 · HP · [F4-272 a F4-275, Astra](../../depuracion/fase4_20261218/MINIMOS_ABIERTOS.md) · [Los centros](../CodexBCentros/CodexBCentros.md) · [Consecuencia formal](../CodexBCentros/CodexBRelojes.md)

**Prueba escrita y recuento exacto externo.** Raíz → cada uno de los
6800 padres \(x=r+589824t\) → subfamilia con \(K=373\) bits de t
y \(b=0,\dots,14\) tritos de t. Sea \(m^{**}_{r,b}(K)\) el primer t
cuya casilla carece de árbol **finito** de cierre por D o (L y R)
permitiendo tanto paridades adicionales como cuantos tritos se quieran.
La precisión puede depender de la rama. Denotar por \(m^*\) el mínimo
de Astra con los tritos fijos. Entonces
\[
       m^{**}_{r,b}(373)=m^*_{r,b}(373)
\]
en **las 102000 entradas**. Se conserva además **672** como primer
\(K\ge373\) en el que todos los mínimos suben respecto de 373, también
por nivel separado. El valor corresponde a \(K=688-16\). El cambio de
precisión se usa sólo para clasificar la casilla de partida. Se continúa
T tras 1, con división por dos en ambos tipos de paso.

## Qué se comprobó

Un árbol con tritos fijos sirve al permitir ambas clases de subdivisión.
Por tanto los t anteriores al mínimo de Astra están ya cubiertos. Para
probar que el mínimo sigue sin cierre se usa el mismo argumento que en
[CodexBCentros](../CodexBCentros/CodexBCentros.md). Se elige una
extensión binaria y se completa a 14 tritos bajo el padre. Se prueba que
aun al aumentar la precisión quedan columnas de medida positiva sin
pase a ninguna banda. Dado el máximo número de tritos de cualquier
árbol finito, escoger una de esas columnas y prolongar con unos más
allá de la máxima fecha binaria. Un cierre anterior persistiría, lo
que contradice S.

* Los [6142 casos previos](../CodexBCentros/CodexBColumnas.csv) de
  mínimos abarcan 85025 entradas contando por nivel. Cada par
  \((r,t)\) se estudia en el mayor b donde es el primer parámetro.
* La [tabla nueva](CodexBAmpliadas.csv) añade los 1502 pares que
  faltaban, 16975 entradas por nivel. El código del nodo es 1 salvo
  por el bit `0` en 281023 y los dos bits `10` en 66463. Cada
  desplazamiento q se mide en el paso al terminar el nodo con
  \(u=b+2\), donde \(b\) es la columna `hasta`. Se contrasta el
  resultado contra [la tabla de Astra](../../depuracion/fase4_20261218/evidencia/siguientes/primeros.csv).
* La última fila adicional corresponde al padre 287983, \(t=22345527\),
  \(x=13179928405231\), fecha \(J=687\), a 671 bits bajo el padre.
  El destino \(24150747554578\) de peso 434 admite la reserva con
  coste inferior a 0,369274291. La casilla está abierta a esa fecha
  incluso con tritos adicionales. También queda abierta en los cortes
  anteriores y al usar menos tritos, pues el cierre se heredaría.
  A fecha 688 baja a \(12075373777289<x\). El argumento de F4-275
  cierra a esa fecha todos los mínimos de partida por el rechazo con
  signo. Esto prueba la afirmación sobre el primer corte común.

## La única fila que exigió afinar el coste

En \(381607,\ t=62892836\) la cota original de la unión de centros
superaba uno. Para \(\lambda=2^{d-J}/3^{16}>1\), se quiere acotar la
medida de los v para los que una continuación de la inversión puede
cruzar la ganancia \(\lambda\). Se conserva la cola de fechas de
[la ecuación (3)](../CodexBCentros/CodexBCentros.md). Para las ocho
primeras fechas el coste por centro se reemplaza por \(C_{10}\) donde
\[
 C_n(a)=1\ (a\le1),\qquad C_0(a)=a^{-2}\ (a>1),\qquad
 C_{n+1}(a)=C_n(2a)+\tfrac13 C_n(2a/3)\ (a>1).
\]
La preimagen par multiplica por dos sin restricción. La impar requiere
una cifra ternaria determinada y cambia el precio por \(2/3\). Tras
esa restricción, el nuevo parámetro recorre de nuevo las cifras
uniformes con coeficiente unidad, pues sólo se ha multiplicado por
dos y dividido por tres una vez. La desigualdad de unión basta. Se
detiene al primer cruce y después de diez pasos se usa la cota previa
del cuadrado. Para \(a\le1\) se cobra uno incluso si hay empate.
Así se controla el posible exceso al atravesar el objetivo de precio.

[CodexBModula](CodexBModula.py) calcula estos costes por recurrencia
y por todas las palabras de longitud diez, repartiendo la masa de
cada cruce temprano entre sus terminaciones. Los valores coinciden.
La [mayor cota](CodexBModula.txt) queda por debajo de **0,981159459**.
Las dos cuentas por bloques y por rachas dan los mismos [centros](CodexBConteo.csv).
También se verifican la trayectoria y S por la segunda ventana de
Astra. La completitud de los candidatos anteriores depende de F4-274,
y la del rechazo común de F4-275. Aquí se comprueba la resistencia de
cada mínimo y del último testigo. La garantía porcentual permanece
igual.

Por [CodexBRelojes.sinCota](../CodexBCentros/CodexBRelojes.lean),
en **cada** una de las casillas clasificadas hay subfamilias que
eluden cualquier cota común prefijada de ambos relojes de encuentro.
La implicación está en Lean. La existencia de la reserva en estas
filas usa la prueba escrita y los recuentos.

## Reproducir en el HP

Primero se pueden reproducir las [6142 entradas anteriores](../CodexBCentros/CodexBCentros.md).
Para las adicionales, usar Python 3.10 o superior y g++ con OpenMP,
GMP y enteros largos de 64 bits. La ruta final debe ser nueva.

```bash
d="$HOME/lab_A/codexB/CodexBPlazo"
tmp=$(mktemp -d "$HOME/trabajoB/CodexBPlazo_XXXXXXXX")
bash "$d/CodexBComprobar.sh" "$HOME/lab_A" 4 "$tmp/recuento"
```
