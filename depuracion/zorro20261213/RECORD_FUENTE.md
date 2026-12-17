# Ratón, Leonas, Cigarras y Vicuñas · Récords de activación y eventos de T

17 de diciembre de 2026 · C204, B195 y A194 · [Cadenas](CADENA_TECHO.md) · [Evidencia](evidencia_record_fuente.txt)

Tomar T en los positivos, x/2 para pares y (3x+1)/2 para impares, también tras 1. En un terminal x>1 el [emparejamiento](EMPAREJAR_FUENTE.md) lleva cada fuente sₙ al mínimo que desaparece a precio cₙ=24n+17, si lo hay. Usar el techo inclusivo M≥x en la red de las cuatro bajadas e inversas. Cada circuito mencionado aquí se forma con flechas activadas a precio ≤M.

## Dos observaciones del primer exceso

Seguir las flechas activas desde x, admitiendo cero pasos. Se dice que hay salida n si se alcanza sₙ con cₙ>M. En T el evento n en fecha i significa T^(i+2)(x)=27n+20, o equivalentemente Tⁱ(x)∈{36n+26,108n+80}. Un evento es exterior si cₙ>M. Se cuentan las fechas desde cero.

**Hay salida n si y sólo si n es el primer evento exterior en T y x está fuera de los circuitos activos.** Se incluye el caso en que la fuente alcanzada nunca tenga flecha global. Por el [detector](DETECTOR_TECHO.md), tener ese primer evento equivale a estar conectado bajo M a sₙ. Una ruta activa da la conexión. La fuente carece de flecha activa y la pertenencia a circuito se transporta en ambas direcciones a lo largo de cada flecha por unicidad de entrada y salida. Recíprocamente, en la componente que contiene a sₙ todos los nodos fuera de circuito están en la única cadena desde el mínimo hasta sₙ. Véase [RecordFuente.exacta](RecordFuente.lean).

Sobre un [rayo](RAYO_FUENTE.md) simple infinito desde x siempre hay una primera flecha de precio superior a M. En efecto, los extremos de las activas están acotados por M. Su índice coincide con el primer evento exterior desde x para todo M≥x. Así coinciden los récords estrictos por encima de x, sin aseverar igualdad de fechas. [RecordRayo](RecordRayo.lean) lo prueba sin suponer que exista tal rayo.

## Un testigo pequeño para la marca más cara

Sea h≥1 con y=Tʰ(x)<x. Supóngase que no hay evento exterior en las fechas 0≤j<h y que x está fuera de los circuitos activos. Entonces hay un máximo cₙ de los precios de ese tramo, con

    x < cₙ ≤ M,      1 < m ≤ y,

donde m es mínimo de componente bajo cₙ y tanto x como m tienen primer evento exterior n bajo cₙ−1. Para x éste ocurre en la primera fecha del precio máximo, estrictamente antes de h. La fecha desde m puede ser posterior a h.

En efecto, bajar el techo hasta el menor L≥x que contiene los precios del tramo. Bajo L los extremos x,y están conectados, pues el comienzo limpio conserva la primera marca o su ausencia y las órbitas se encuentran. Un terminal está aislado bajo su propio valor, por lo que L>x. Así L=cₙ y el primer evento exterior bajo L−1 es n. Hay salida n desde x a ese techo, por persistencia de los circuitos. Sea m el mínimo de su componente bajo L−1. Si m desapareciera al activar L, la flecha sₙ→m cerraría la cadena que pasa por x, contra la hipótesis. Luego m sigue siendo mínimo bajo L y m≤y. El detector en L−1 da la marca común. [EventoMaximo.compartir](EventoMaximo.lean) formaliza el argumento.

El [control](control_record_fuente.py) contrasta la cadena, las órbitas y las componentes generadas por todas las bajadas. En M=262144 encuentra 9601 terminales en circuito y 12244 con salida. Para h de 1 a 32 hay 63 pares (x,h) que cumplen las hipótesis del testigo. Los resultados son finitos.
