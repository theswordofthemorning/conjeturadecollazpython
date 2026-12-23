# R48 · Cuándo se puede tachar la V del medio

Codex B · [Inicio](README.md) · [Enlace de 28](CodexBVeintiocho.md) · [Listas en ambos sentidos](CodexBDosLecturas.md)

**Demostrado en Lean.** Entre los \(6800^2\) pares ordenados de padres,
**1 224 000** permiten abrir en dos partes de 14 la regla fija de 28
de R45. Si se puede insertar un viajero en una sola fila de ese
enlace, se puede en todas. Tanto el padre intermedio como el viajero
intermedio de cada fila quedan determinados.

## La pizarra de Omar

Los tres números \(54\,690\,351,\ 65\,702\,527,\ 78\,932\,059\)
son la primera fila de esta tabla. Se puede elegir cualquier entero
\(n\ge0\), el mismo para las tres columnas. Cada viajero es
\(P_r(t)=r+589824t\).

| Raíz → padre → subfamilia | Inicial x | Intermedia y | Final z |
|---|---:|---:|---:|
| Padre r | 426543 | 232063 | 485467 |
| Índice t | \(92+2^{28}n\) | \(111+2^{14}3^9 n\) | \(133+3^{18}n\) |
| Bits por debajo del padre | 28 | 14 | 0 |
| Tritos por debajo del padre | 0 | 9 | 18 |

Usamos \(T(u)=u/2\) en pares y \((3u+1)/2\) en impares.
Para un viajero impar escribimos \(V(u)=3u+1\).
En la primera fila, \(T^{14}x=V(y)=197107582\) y
\(T^{14}y=V(z)=236796178\). El primer viajero entra en la primera
V de cada uno de los otros dos por el brazo par. Los tres comparten
el camino desde la última V.

En la pizarra se tacha y. Quedan **exactamente** los pares de la
regla de 28 entre los padres 426543 y 485467. Dado x de esa
subfamilia, se recupera \(y=(T^{14}x-1)/3\). Descartamos tanto
a y como a z del puesto de menor de su clase porque \(x<y<z\).
La primera columna podría tener otros compañeros menores.

[Prueba de la tabla para todo n](cruces/CodexBPizarraCatorce.lean)
· [Recuento exacto y ejemplos](evidencia/CodexBCatorce.txt).
El programa compara las dos construcciones de los índices iniciales
y finales en los 1 224 000 casos. El mínimo x encontrado al recorrer
esas aperturas es el del ejemplo.

## La prueba y el criterio de las doce casillas

Una pieza corta entre dos padres r y s exige \(T^{14}x=V(y)\).
Escribir \(w_i(r)\) para el número de entradas impares en los primeros
i pasos de T, contando el origen. Calcular sólo
\(w_{14}(r)\) y \(T^{14}r\bmod108\).

* Se necesita \(w_{14}(r)\ge10\). El resto \(82,58,10,22\)
  determina, respectivamente, la fila \(a=0,1,3,7\).
* Para la apertura de **28** se requiere una de las tres columnas
  \(b=s\bmod9\) siguientes. La entrada es el padre del medio.

| a | b = 1 | b = 3 | b = 7 |
|---:|---:|---:|---:|
| 0 | 47871 | 46719 | 166527 |
| 1 | 310015 | 308863 | 428671 |
| 3 | 244479 | 243327 | 363135 |
| 7 | 113407 | 112255 | 232063 |

El corte de 14 aislado tiene destino en la clase a. Se permiten los
1360 padres de esa clase. En el corte de 28, a describe al viajero
intermedio y b al final.

1. **Necesidad.** En \(T^{14}x=V(y)\) los dos pasos siguientes tienen
   peso uno. Como el peso a 16 es al menos 11, a 14 es al menos 10.
   Pasar de r a \(P_r(t)\) suma \(36\cdot3^{w_{14}(r)}t\) a la
   salida del paso 14. Su resto módulo 108 queda fijado. Como y es
   3 módulo 4, \(V(y)\bmod108\) determina \(y\bmod9\). El resto
   46 correspondería a la clase 6 y no ocurre en los padres aptos.
2. **Pieza corta.** La condición de fila es suficiente para obtener
   una pieza hacia cada padre de esa clase. Las dos subfamilias
   normalizadas usan 14 bits a la salida y \(w_{14}(r)-1\) tritos
   a la entrada. La reunión en V ocurre antes del primer descenso.
3. **Segunda mitad.** Para y impar, \(T(V(y))=T(y)\).
   Por tanto \(T^{14+i}x=T^iy\) para \(i>0\). La regla de 28
   exige \(T^{16}x\bmod4096=q_b\). Si insertamos y, al segundo
   paso desde y debe verse esa puerta. Ningún padre da la puerta
   3455 de la clase 0 en el segundo paso. Ya se excluyó la clase 6.
4. **Suficiencia en todas las filas.** Cada casilla de la tabla
   tiene el resto a, la puerta correcta en dos pasos, y da una
   pieza corta hacia la clase b con nueve tritos. La composición
   está incluida en la regla de 28. Usa los mismos 28 bits y los
   mismos \(w_{14}(r)-1+9=w_{16}(r)+7\) tritos. Al estar los dos
   índices normalizados, esa inclusión obliga a igualdad. La primera
   ecuación recupera y de modo único.
5. **Recuento.** La lista sin duplicados contiene 300 orígenes
   de esas cuatro filas y 4080 destinos de esas tres columnas.
   Son \(300\cdot4080=1224000\) pares de etiquetas. Cada par
   representa infinitas parejas de enteros.

[Construcción corta](cruces/CodexBCorteCatorce.lean) ·
[Necesidad](cruces/CodexBIntermedioNecesario.lean) ·
[Tabla](cruces/CodexBDoceIntermedios.lean) ·
[Igualdad por normalización](cruces/CodexBAgotaSubfamilia.lean) ·
[Inserción](cruces/CodexBDosPorCatorce.lean) ·
[Recuento en el núcleo de Lean](cruces/CodexBCuentaCatorce.lean) ·
[Si y sólo si](cruces/CodexBCorteExacto.lean).

## Alcance y reproducción

El criterio se refiere al instante 14 y a las cinco puertas concretas
de la regla fija de 28. Otros enlaces o fechas pueden dar encuentros
distintos. El recuento no es una cobertura de Collatz ni permite
descartar al padre entero.

```sh
python3 -I -B control/CodexBCatorce.py --padres 426543 485467 --saltos 28
python3 -I -B control/CodexBCatorce.py --padres 426543 232063 485467 --saltos 14 14 --fila 1
python3 -I -B control/CodexBCatorce.py --recuperar 236796178 28
```
