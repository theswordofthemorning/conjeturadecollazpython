# Codex B · Salidas arbitrarias en las casillas de F4-258

20 de diciembre de 2026 · HP · [Corte de referencia](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)

**Resultado.** Toda casilla de la muestra con una cola abierta de 416 unos bajo
las hipótesis de F4-258 admite tantas salidas de rachas como se quiera. En
cada recorrido finito queda una subfamilia infinita sin cierre por las tres
filas en todo ese tramo. Los tritos se mantienen fijos. El entero puede
cambiar con el recorrido. La afirmación sobre la muestra usa el perfil
externo de Astra como dato inicial.

Raíz → uno de 6800 padres \(P_r(t)=r+589824t,\ t\ge0\) → subfamilia
de 373 bits y \(b\) tritos bajo el padre, \(0\le b\le14\) → cola elegida
de 416 unos, precedida por un cero en 138399 → recorridos siguientes.
La muestra fija **una** casilla por padre, la del mínimo de F4-224.
El saldo nuevo de cobertura acreditado aquí es cero. Todos los padres
siguen abiertos en este corte.

## Enunciado que comprueba Lean

Se usa \(T(z)=z/2\) para par y \((3z+1)/2\) para impar, sin parar en 1.
El peso cuenta impares antes de la fecha indicada. Tomamos literalmente
[`PrecioLibre.pase`](../../depuracion/fase4_20261218/lean/PrecioLibre.lean) y
[`FinDeRacha.cierre`](../../depuracion/fase4_20261218/lean/FinDeRacha.lean).
Para \(Z=T^j x\), las filas son \(D=Z\), \(L=\lfloor Z/3\rfloor\),
\(R=3Z+(Z\bmod3)\), con pesos efectivos \(w,w-1,w+1\).
Cierre significa pase D o ambos pases L y R. Se permiten los mismos
relojes libres y la misma excepción de orden para pendiente estricta.

[`CodexBItera.arbitrarias`](CodexBItera.lean#L218) supone \(u\le16\),
\(H=389, W\ge246\) o \(H=390, W\ge247\) con \(W=w_H(x)\).
El representante \(x\) ya tiene los 416 unos a partir de H y carece de
cierre a fecha \(J=H+416\). En la aplicación \(u=b+2\).
Se puede escoger una sola vez un bit \(a\) y luego cualquier calendario
de esperas adicionales y cualquier número finito \(r\) de salidas.
Para la [palabra construida](CodexBItera.lean#L57) de longitud \(d\)
existe \(0\le B<2^d\) tal que para **todo** \(t\ge0\)
\[
 y=x+2^J3^u(B+2^d t)
\]
tiene la palabra indicada y carece de cierre a todas las fechas desde
\(J\) hasta \(J+d\), inclusive. Su paso equivale a fijar
\(J+d-16\) bits y los mismos \(b\) tritos bajo el padre.
Para \(x>1\) todos estos enteros superan 1.
La ausencia previa de cierre se sigue también por persistencia donde
el peso ya es positivo y el estado es unidad módulo 3.

## Cómo funciona la prueba

1. Sea \(V+1=3^{n+2}q\), con \(n=414\) en el arranque. Si faltan D y L
   se permite \(a=0\). Si faltan D y R se permite \(a=1\). Se pide
   \(0a1^k\) en orden temporal, con \(k\ge0\). El primer cero termina
   la racha y al paso siguiente aparece resto 1 módulo 3. Con
   \(h=k+2\) y \(C=T^h V\), se tiene \(C\equiv2\pmod3\) y
   \[
      2^h(C+1)=3^{h-1}(3^{n+1+a}q+1).
   \]
   Para el destino R se multiplica la derecha por 3.
2. Para todo visitante visto durante los últimos \(h\) pasos, de
   entrada \(Y\) y peso \(v\), definimos
   \(E=2^h(T^hY+1)-3^v(Y+1)\). Un paso impar triplica E, un par
   suma \(2^i\) en la posición \(i\) contada desde cero.
   [El máximo](CodexBSalidas.lean#L25) es \(3^{h-1}\).
   Alcanzarlo exige uno o dos pares.
3. El precio da un reloj de más de \(h\) pasos. Se corta al visitante
   antes de los últimos \(h\) y se cancela ese tramo en el precio,
   incluida la condición de orden en igualdad. Para \(c=h-1\) en D
   o \(c=h\) en R resulta
   \[
   3^v(Y+1)+E=3^c(3^{n+1+a}q+1).
   \]
   La divisibilidad y el caso de igualdad dan \(v\le c\).
   Si \(E<3^c\), con \(g=c+a-v\), queda
   \(Y=3^{n+g}(3q)+D'\), \(0\le D'<3^g\).
   El prefijo del visitante tendría pase a ese valor, excluido por
   [FrentePositivo.evita de Astra](../../depuracion/fase4_20261218/lean/FrentePositivo.lean).
   El margen usado es \(j=H+2, w=W+1, s=153\),
   \(j+9\le w+s\), \(2^j\le3^w\), \(2^{n+s}\le3^n\).
4. Por tanto \(E=3^c\). R queda descartado. En D, el peso es
   \(v=h-1\) o \(h-2\). El prefijo da un pase a la fila \(a\)
   o \(a+1\) en la numeración L=0, D=1, R=2, ambas excluidas.
   Quedan [ausentes D y R](CodexBSalidas.lean#L311) para cualquier k.
5. [La iteración](CodexBItera.lean#L95) actualiza \(s'=s+2-a\) y toma
   \(k=2s'+2+\mathrm{extra}(s)\), donde el último término es
   cualquier natural. Basta porque \(2^3\le3^2\). Tras la primera
   salida se usa siempre \(a=1\). Cada bloque contiene una racha de
   unos positiva antes del cero siguiente. [La persistencia](CodexBItera.lean#L143)
   cubre los prefijos. [La realización](CodexBItera.lean#L173) usa
   `ReservaSigno.casilla` y transporte de cada pase en su clase.

## Qué queda fuera del teorema

El [recuento](CodexBRecuento.txt) lee las ausencias iniciales de
[`perfilRacha.csv`](../../depuracion/fase4_20261218/evidencia/racha/perfilRacha.csv)
de F4-258, calculadas por Astra. Lean comprueba la implicación para
todo representante que cumpla las hipótesis. Las etiquetas iniciales
siguen siendo datos de cálculo exacto externo. Se cotejan los pesos,
las condiciones aritméticas y representantes por inversión de las
paridades. Para los dos niveles extremos se construye al menos una salida
por cada elección permitida y cuatro en los padres indicados en el registro.

| Tritos bajo el padre | Casillas abiertas | Ambas elecciones | Sólo 01 | Sólo 00 |
|---:|---:|---:|---:|---:|
| 0 | 6142 | 5314 | 825 | 3 |
| 14 | 5426 | 4695 | 729 | 2 |

Las opciones «sólo» se refieren al criterio de esta prueba.
El argumento descarta un tope uniforme de salidas que baste para cerrar
esas casillas por D o L y R. Sigue abierta una estrategia con una espera
dependiente del entero, con más información ternaria o con otros socios.
La existencia de un mismo positivo que evite el cierre para siempre
tampoco se deduce de las palabras finitas.

## Reproducción en el HP

Los dos scripts sólo leen el laboratorio. El de Lean trabaja en un
directorio temporal y comprueba cada módulo con `leanchecker`.
El [registro](CodexBAxiomas.txt) contiene versión, huellas y axiomas.

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2
d="$HOME/lab_A/codexB/CodexBSalidas"
python3 -B -I "$d/CodexBVerifica.py" --laboratorio "$HOME/lab_A" --temporal "$HOME/trabajoB"
python3 -B -I "$d/CodexBRecuento.py" --evidencia "$HOME/lab_A/depuracion/fase4_20261218/evidencia" --salidas 4 --tope 16
```
