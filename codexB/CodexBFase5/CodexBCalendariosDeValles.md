# Otros 39 patrones y cómo se distinguen de los primeros

Codex B · R219–223 · Fase 5 · 22 de diciembre de 2026  
[Red por valles](CodexBValles.md) · [Imitación por padre](CodexBImitacionDeValles.md) ·
[Las 39 plantillas de R53](CodexBPatrones.md)

## Lo que se ha fijado

Raíz → padre \(P_r(t)=r+589824t\) → una subfamilia de **dos bits** y cero tritos, elegida para que en la fecha 16 de T comiencen dos salidas impares consecutivas. En efecto, \(T^{16}P_r(t)=T^{16}r+3^{p+2}t\) donde \(p\) es el peso de los primeros 16 pasos. La condición de terminar en 3 módulo 4 fija un único resto de t módulo 4.

Dentro de esa subfamilia las fechas de los puentes anteriores a 16 están determinadas por \(r\bmod65536\). Las cinco copias ternarias de la misma cabecera dan la misma respuesta. Las subfamilias de trece bits y cero tritos elegidas en R217 están incluidas en la elección de dos bits.

**Demostrado en Lean.** Hay exactamente 39 listas posibles. Cada una se realiza y ninguna tiene más de dos fechas. La clasificación deja libre el valor de llegada. Se conserva el calendario al elegir cualquiera de las cuatro entradas a la imitación.

## R219 · Todo viajero llega como valle

En cada padre se cumple \(w\bmod32\in\{7,15,27,31\}\) por el peso de los primeros cinco pasos. Además \(3\nmid w+1\) y \(9\nmid2w+1\). En la coordenada \(s=(w+1)/4\), esas condiciones excluyen tener un antecesor ascendente y garantizan una subida. También excluyen el final 6 módulo 8. Por tanto un viajero **ya es** un valle de las veinte clases abiertas y
\[
               B(P_r(t))=(r+1)/4+147456t .
\]
[Prueba para todo índice](cruces/CodexBTodoPadreEsValle.lean). Cada padre queda contenido en una de las veinte clases porque todos sus viajeros tienen el mismo resto módulo 72. Dentro de esa clase, su paso deja fijos otros 11 bits.

## R220–222 · Cómo se predice una fecha

Un punto x es fecha de cima si \(x\bmod4=3\) y \((x+1)/4\) es una de las doce clases de cima. Esto se decide módulo 288. El resto de los pasos conserva la coordenada reducida. [Lean](cruces/CodexBCalendarioDeCimas.lean) prueba que el número de fechas marcadas da una ruta de esa longitud desde la coordenada inicial hasta la final.

Para predecir el calendario anterior a 16 se usa \(g=r\bmod65536\).

| Fecha i | Prueba |
|---|---|
| 0 | Es valle y queda sin marca |
| 1 | \(Tg\bmod32\in\{3,11,19\}\) |
| 2 a 11 | Aplicar el criterio normal de cima a \(T^ig\) |
| 12 | \(x=T^{12}g\) satisface \(x\bmod16=3\) y \((x+1)/4\) tiene entrada ascendente |
| 13 a 15 | Ninguna marca |

La clave es \(T^2(4s-1)=9s-1\). Tras las dos primeras salidas coinciden los tritos necesarios incluso si cambió la copia ternaria. Al otro extremo, en las tres fechas posteriores a una cima no puede empezar `11`. Cuatro fechas después de una cima de final 11 módulo 32 tampoco puede empezar `11`. De ahí la prueba con un bit menos en la fecha 12.
[Últimas tres fechas](cruces/CodexBTresFechasSinCima.lean) ·
[Predicción completa](cruces/CodexBCalendarioPorCabecera.lean).

## R223 · Recuento y cruce con las antiguas 39 plantillas

Cada calendario se codifica por la suma de \(2^i\) sobre sus fechas. [Lean](cruces/CodexBTreintaYNueveCalendarios.lean) coteja mediante el núcleo la lista completa contra las [1360 cabeceras](cruces/CodexBCincoCopias.lean). El teorema `todos` prueba la realización en ambos sentidos.

**Recuento exacto con Python** sobre los 6800 padres. Las cuatro elecciones de R217 coinciden en todas las fechas anteriores a 16. Hay 1385 padres sin puente en ese tramo, 4805 con uno y 610 con dos. Se cruzaron estos grupos con el lector R53 de la red de 14 y 28. Se ocupan **447 pares** de clases.

| Padre | Plantilla R53 | Fechas de cima |
|---:|---:|---:|
| 27 | 27 | 6 |
| 495 | 27 | 10 |
| 1951 | 511 | 6 |

Una partición separa a 27 de 495. La otra separa a 27 de 1951. La coincidencia en el número 39 no da una traducción entre las particiones. El criterio de R53 compara decisiones de descarte y éste compara fechas de puentes.

[Script](control/CodexBImitaValles.py) · [Listas, cantidades y cruce](evidencia/CodexBImitaValles.txt). Los conteos de padres por calendario y de pares ocupados pertenecen al control Python. La lista de calendarios posibles y su realización sí están en Lean.

