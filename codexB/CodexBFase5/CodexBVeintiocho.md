# R45 · Cinco puertas y un límite de 28 bits

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Mapa](CodexBRelaciones.md) · [Pruebas](CodexBPruebas.md)

**Qué se puede tachar.** Elige dos padres, aunque sean el mismo.
Hay una subfamilia del primero que se reúne, fila por fila, con
una del segundo. El primer viajero es menor. La primera reunión
sucede en la primera V del segundo, sin que ninguno haya bajado de
su propio inicio. Desde esa V basta seguir una trayectoria. El
segundo queda descartado como menor contraejemplo.

La regla sirve en cualquier lista finita de padres. Por enlace,
[R44](CodexBListaLibre.md) usaba de 83 a 95 bits en la salida
del primer padre. **Aquí bastan 28**. Hay un sentido preciso en el
que esos 28 son necesarios para 7 126 400 parejas ordenadas. Se
permite cambiar el plazo de una fila a otra dentro de una cota
común. Cambiar el lugar de encuentro deja otra pregunta abierta.

## Convenciones y lectura por filas

C es Collatz clásico. T aplica un paso par o un paso impar seguido
de la división entre dos. Sea \(w_j(x)\) el número de entradas
impares de T en j pasos. Para un impar y, \(V(y)=3y+1\).

En el árbol, raíz → padre \(P_r(t)=r+589824t\) → subfamilia
\(t=c+2^b3^h n\) a b bits y h tritos, con \(n\ge0\).
Los [6800 restos r](../../depuracion/zorro20261213/padres_tres_20261215.txt)
satisfacen \(r\equiv3\pmod4\), y su peso \(p=w_{16}(r)\) está entre
11 y 16. Cada uno conserva ese peso para cualquier t.

**Demostrado en Lean.** Para todos los padres r y s hay una pareja
única de restos \(u<2^b,\ v<3^h\) en la regla fija
\[
 b=28,\qquad h=p+7,\qquad
 x=P_r(u+2^b n),\qquad y=P_s(v+3^h n).
\]
Estas son **todas** las parejas de esa regla. Se cumple \(x<y\),
\(T^{28}x=V(y)\), \(C^{b+h}x=2V(y)\) y \(C^{b+h+1}x=C(y)\).
Si a cualquiera de los dos relojes se le da libertad de detenerse
antes, la única coincidencia de esos prefijos sigue siendo el final.

* [El paso corto](cruces/CodexBPasoVeintiocho.lean) y
  [la primera visita](cruces/CodexBVSinRepetir.lean).
* [Índices exactos](cruces/CodexBUnionCorta.lean) en `exacta` y
  `unica`. `encuentro` recoge los dos brazos, la ausencia de
  repeticiones y [el descarte](cruces/CodexBCincoDescartes.lean).
* [Regla fija](cruces/CodexBNudoCorto.lean) en `adelante` y `atras`.
  Un viajero determina a su vecino en cada sentido, si existe.
  La lectura sin etiquetas que utiliza esos dos teoremas se limita a
  la regla fija.

## De dónde salen los 28 bits

Los primeros 16 pasos pertenecen al padre de origen y llevan a
\(g=T^{16}x=T^{16}r+3^{p+2}t\). En todos los padres \(g>2x\)
y cada paso positivo de ese tramo supera x. Luego se fija el resto
\(g\bmod4096=q\) según el destino. Un 1 en la palabra representa
una entrada impar en T. Se lee desde la izquierda.

| s módulo 9 | q | Doce paridades | \(T^{12}q\) |
|---:|---:|:---|---:|
| 0 | 3455 | 111111100010 | 5536 |
| 1 | 1215 | 111111010010 | 1948 |
| 3 | 2719 | 111110111000 | 4357 |
| 6 | 1983 | 111111011000 | 3178 |
| 7 | 1951 | 111110110010 | 3127 |

Hay ocho impares y la última entrada es par. En cada fila de
la tabla \(T^{12}q\equiv V(s)\pmod{27}\). El primer ajuste exige
12 bits del índice t. Después se iguala la salida a \(V(P_s(j))\).
El segundo ajuste exige 16 bits más. En total son 28. De los
\(p+2+8\) tritos que se transportan, tres ya estaban fijados por
\(V(s)\). Quedan \(p+7\) para el destino.

[Arranque](cruces/CodexBArranque.lean) · [6800 prefijos](cruces/CodexBPadresAltos.lean)
· [Cinco puertas](cruces/CodexBCincoPuertas.lean) ·
[Dos ajustes coprimos](cruces/CodexBNudoCorto.lean) ·
[Conservación de la pendiente](cruces/CodexBSaldoCorto.lean).

## El caso donde no se puede ahorrar un bit

Tomar los 2625 padres de peso once y los 2720 destinos con
\(s\bmod9\in\{1,6\}\). Sea \(z=r\bmod65536\).
Los tres renglones son disjuntos.

| Condición | Parejas ordenadas | Mínimo de pasos T | Bits iniciales | Tritos finales | Pasos C hasta la V |
|---|---:|---:|---:|---:|---:|
| \(s\bmod9=1,\ z=47871\) | 6800 | 14 | 14 | 9 | 24 |
| \(s\bmod9=1,\ z=53759\) | 6800 | 15 | 15 | 10 | 26 |
| Resto de ese grupo | 7 126 400 | 28 | 28 | 18 | 47 |

**Demostrado en Lean.** [Recuento y ausencia de duplicados](cruces/CodexBCuentaParejasOnce.lean).
Para viajeros individuales de esos padres con \(x<y\) la tabla
agota las posibilidades de \(T^d x=V(y)\) hasta 28 inclusive.
En los dos casos excepcionales también se puede usar el enlace de
28. En el resto del grupo, si se llega en 28, la puerta de la tabla
es obligatoria. Se comprueba [el tramo hasta 15](cruces/CodexBOncePrefijo.lean)
en [todos los padres](cruces/CodexBOnceCertificado.lean). Para el sufijo
se usa \(251\le g,\ 91g\le251x,\ 3\nmid g\). Una llegada a la V de
un mayor debe satisfacer \(273g<251T^i g\). Se comprueban las dos
salidas posibles por un [árbol de congruencias](cruces/CodexBOnceSufijo.lean)
de [doce niveles](cruces/CodexBOncePuerta.lean). Véase
[la clasificación](cruces/CodexBParejasOnce.lean) y las
[dos construcciones adicionales](cruces/CodexBDosExcepciones.lean).

**Sentido del mínimo para subfamilias.** Escribir dos índices
\(u+2^b3^a n\) y \(v+2^e3^h n\). Pedir para valores de n
arbitrariamente grandes que \(x<y\) y que x visite \(2V(y)\)
con plazo común finito. Es el brazo par de la primera V del mayor.
[La extracción de fecha](cruces/CodexBPrecioVeintiocho.lean)
da en alguna de esas filas una visita en T con \(d+e=b\) y
\(w_d(x)+a=h+1\). En el grupo de 7 126 400 obliga a
\(b\ge e+28,\ h\ge a+18\), con igualdad en el segundo límite si
hay igualdad en el primero. Se trata de diferencias de resolución.
[Pasar de T a C](cruces/CodexBRelojVeintiocho.lean) confirma el
límite de 47 pasos. Para las dos excepciones,
[la disyunción](cruces/CodexBDosPasosCortos.lean) da la fecha
temprana y su peso, o al menos 28 pasos y 19 impares.

**Alcance.** El mínimo exige entrar en esa V por el brazo par.
Hay otros relojes y otros lugares de encuentro. No se ha clasificado
el coste mínimo de las demás parejas de padres. Los recuentos de
la tabla son de etiquetas, sin convertirlos en porcentajes de Collatz.

## La misma regla en una lista

Se puede elegir la regla fija o usar los dos atajos cuando se
cumplen las condiciones de la tabla. La lista determina el total
de bits B y tritos H sumando los de cada enlace. En cada posición
se fijan los bits **posteriores** y los tritos **anteriores**.
Para cualquier par de posiciones se usan las sumas de los enlaces
que quedan entre ellas. Se conserva el mismo n en toda la fila.

[Elección](cruces/CodexBFichaCorta.lean) · [Unión](cruces/CodexBUnionCorta.lean)
· [Corte y subfamilia intermedia](cruces/CodexBListaCorta.lean).
Para excluir una repetición se usa la ganancia
\(5V(y)\ge6V(x)\). Si quedan 111 enlaces, ni la cota del máximo
del enlace anterior alcanza el extremo. Una vuelta más corta
queda excluida por la [separación de potencias](cruces/CodexBSeparacion5947.lean)
y [el intervalo ya verificado](cruces/CodexBRetorno5947.lean).
Esto excluye un retorno a un valor mayor que 4 con período de C
a lo sumo 5947. Es una herramienta local para esa prueba.

**Recorrido exacto en la fila cero.** Del padre 27 al 589807 en
orden creciente, pasando por los 6800.

| Elección | Bits iniciales | Tritos finales | Pasos C desde el primer impar |
|---|---:|---:|---:|
| [64 impares](evidencia/CodexBRecorrido6800.txt) | 607831 | 509551 | 1 117 383 |
| [28 bits](evidencia/CodexBRecorridoCorto.txt) | 190372 | 128807 | 319180 |
| [Con atajos](evidencia/CodexBRecorridoAtajos.txt) | 190344 | 128789 | 319134 |

El [lector](control/CodexBListaCorta.py) recorre C paso por paso
con `--clasico`. [Salidas y ejemplos](evidencia/CodexBListaCorta.txt).

```sh
python3 -I -B control/CodexBListaCorta.py --lista 91 159 --clasico
python3 -I -B control/CodexBListaCorta.py --lista 47871 91 --atajos --clasico
python3 -I -B control/CodexBListaCorta.py --todos --atajos --clasico
```

[Qué ocurre al repetir etiquetas](CodexBFraccionDeVuelta.md) ·
[Recuperar el origen con la última V y dos exponentes](CodexBRecupera.md).
