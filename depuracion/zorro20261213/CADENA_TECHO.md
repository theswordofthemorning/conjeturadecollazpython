# Ratón, Leonas, Cigarras y Vicuñas · Cuándo se completa un circuito

17 de diciembre de 2026 · C203, B194 y A193 · [Emparejamiento](EMPAREJAR_FUENTE.md) · [Evidencia](evidencia_cadena_techo.txt)

Fijar un techo entero M≥1 en la red P,D,R,V e inversas. En el emparejamiento de terminales mayores que 1 usar sólo las flechas sₙ→m con cₙ=24n+17≤M. Aquí sₙ es la hoja de 16n+11 y m el mínimo que desaparece al activar cₙ.

## Clasificación a techo fijo

En una componente con mínimo b, cada terminal x>1 pertenece exactamente a una de estas dos partes.

- Hay un circuito de flechas ya activas que pasa por x.
- Se llega de b a x por una cadena de flechas ya activas, posiblemente vacía.

Todo terminal de la componente del 1 pertenece a un circuito ya completo. Si la componente tiene una fuente cerrada sₙ, la cadena desde b termina en ella. Esta afirmación usa la palabra cerrada para cₙ>M. Un cierre en n significa otra cosa, la conexión previa de sₙ y dₙ=18n+13 cuando llega el momento de activar cₙ.

En efecto, según [EmparejarTecho.entrada](EmparejarTecho.lean), un terminal de la componente distinto del mínimo tiene un predecesor activo. Sólo el mínimo carece de entrada. Al retroceder desde un terminal hay que alcanzar el mínimo o repetir un nodo. La repetición da un circuito y la unicidad de entrada impide que lo alcance el mínimo. [CadenaTecho](CadenaTecho.lean) formaliza este argumento, incluida la disyunción exclusiva.

## Criterio local

**Al activar cₙ se completa un circuito por sₙ exactamente cuando el mínimo de sₙ bajo cₙ−1 supera al de dₙ bajo ese mismo techo.**

Si son iguales hay cierre y no se dibuja la flecha. Si difieren, se dibuja sₙ→m hacia el mayor de los dos mínimos. Si m pertenece a la componente de sₙ ya había una cadena activa m→…→sₙ. La nueva flecha completa su circuito. En caso contrario, la vuelta desde m hasta la primera visita a sₙ tendría que usar sólo flechas anteriores, ya que la única nueva sale de sₙ. Eso los conectaría de antemano, contradicción.

[PrecioCircuito.mayor](PrecioCircuito.lean) certifica el criterio. En un circuito, elegir la flecha de mayor índice n. Toda la vuelta hasta sₙ después de esa flecha queda bajo cₙ−1, así que su destino m es el menor nodo del circuito y H(m)=cₙ. La fórmula del [precio mínimo](PRECIO_MINIMO.md) y la pertenencia al circuito dan esta última lectura.

## Seguir las 920 cadenas

    python3 -B control_cadena_techo.py --inicio 10000 --hasta 8619065 --pasos 512 --cortes 20000 50000 100000 200000 1000000 4000000

El [control](control_cadena_techo.py) parte de las [920 cadenas](RAYO_FUENTE.md) con aristas aún abiertas tras n=10000. Se cotejan los extremos y las longitudes con el emparejamiento explícito. Para cada primer nodo se comprueba su llegada a 1 por T, con un límite de 512 pasos. Su [techo de conexión con 1](DETECTOR_TECHO.md) acota el índice necesario para completar el circuito por la clasificación anterior.

Para continuar se guarda la salida de cada índice hacia un índice mayor o hacia 1. Desde dₙ se calcula una hoja y se siguen las salidas anteriores. Se conserva para cada cadena abierta su mínimo, longitud y etiquetas iniciales. Si la componente de sₙ tiene el mayor mínimo se registra su circuito. Si tiene el menor, se concatenan las dos cadenas y se reúnen sus etiquetas. El control se detiene ante un cierre, que no se presentó en este intervalo.

A n=1000000 faltaban nueve cadenas y a n=4000000 quedaban dos. La última cadena inicial, con primer nodo 77671, se incorporó en **n=8619065**, altura **206857577**, justo en la mayor cota obtenida. Las 920 quedaron en 906 circuitos distintos de longitud máxima 13. En 63 casos el circuito estaba completo antes de la cota dada por la llegada a 1. Los índices precisos son un cálculo finito en Python.

Los [récords sobre las cadenas activas](RECORD_FUENTE.md) permiten [acotar cuántos terminales faltan por incorporar](DENSIDAD_CIRCUITOS.md) a cada techo.
