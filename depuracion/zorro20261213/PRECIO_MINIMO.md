# Ratón, Leonas, Cigarras y Vicuñas · El menor techo que permite llegar a un menor

17 de diciembre de 2026 · C148, B139 y A138 · [Fuentes](TECHO_TERMINAL.md) · [Cierres](CIERRE_TECHO.md) · [Evidencia](evidencia_precio_minimo.txt)

Para m>1 llamar H(m) al menor entero L con Red L m y para algún y<m. Dejar H(m) sin definir si no existe esa conexión. Red L admite las cuatro bajadas P, D, R, V y sus inversas en [1,L]. Un terminal es un positivo sin bajadas. T(x)=x/2 para x par y (3x+1)/2 para x impar, prolongado tras 1.

**Los valores H(m)>m están en biyección con los índices n≥0 sin cierre.** A cada uno corresponde la altura cₙ=24n+17 y un único m que deja de ser mínimo. Se obtiene m directamente de dos componentes bajo cₙ−1.

## Qué ocurre al subir una unidad

Sean sₙ la única hoja de 16n+11 y dₙ=18n+13. Hay cierre en n si bajo cₙ−1 ya se conectan sₙ y dₙ. El [criterio de ciclos](MAXIMO_CICLO.md) identifica estos índices con los ciclos ajenos al 1.

Si un mínimo x de una componente bajo M se conecta a un y<x bajo M+1, entonces M+1=cₙ para algún n sin cierre. En efecto, [ProyeccionTecho.conservar](ProyeccionTecho.lean) mantiene las conexiones entre vértices antiguos si no hay flecha nueva o si ésta ya era interna. En el caso de dos componentes diferentes, al añadir cₙ se conectan sₙ y dₙ mediante las ramas R y D.

Para ver que sólo se unen dos componentes antiguas, usar el [detector](DETECTOR_TECHO.md). La primera marca exterior de x es el índice del primer evento en su órbita, si lo hay. Un evento de índice a bajo M se reconoce en las entradas 36a+26 y 108a+80 cuando cₐ>M. Al subir a M+1=cₙ, toda órbita cuya primera marca no era n conserva su primera marca, incluida la ausencia de marca. Entre estos vértices se conservan las conexiones porque también se conserva la condición de que sus órbitas se encuentren. Todos los vértices con primera marca n ya estaban en la componente de sₙ.

Por tanto, si los mínimos de las componentes de sₙ y dₙ son u y v, con u≠v, se pierde exactamente **máx(u,v)**. El mínimo de una de las componentes puede ser 1. [SaltoMinimo](SaltoMinimo.lean) certifica el cambio de marca y [PrecioMinimo](PrecioMinimo.lean) demuestra la unicidad, la fórmula y la equivalencia con la falta de cierre.

## Dominio exacto

Para x>1 no terminal hay una bajada disponible bajo x y H(x)=x. Un terminal x queda aislado cuando aparece, ya que todas las bajadas son estrictas. Dos positivos se conectan bajo algún techo si y sólo si sus órbitas en T se encuentran. Cada bajada une órbitas que se encuentran, y un encuentro permite usar los dos tramos finitos de T bajo el mayor valor visitado.

Así, [CoberturaPrecio.cubre](CoberturaPrecio.lean) da H(x)>x finito exactamente para los terminales x>1 que se encuentran con la órbita de algún y en [1,x). Se obtiene en Lean la equivalencia

    Todo positivo llega a 1  ↔  todo terminal x>1 tiene un precio finito mayor que x.

Para la vuelta se induce sobre x. Una bajada o una conexión a un y<x permite usar su llegada a 1. Demostrar la cobertura de todos los terminales sigue siendo el problema abierto. Hay que distinguir la altura a la que se activa la propia fuente de x del techo necesario para alcanzar un menor.

## Contraste independiente

    python3 -B control_precio_minimo.py --hasta 240017 --caminos 1024

El [control](control_precio_minimo.py) compara la red de todas las bajadas con una red que conserva una sola bajada por vértice y añade los puentes de las dos ramas. Hasta 1024 inclusive también recorre por búsqueda todas las componentes que contienen mínimos pendientes. Se obtuvieron 10001 pérdidas y ningún cierre. En 2707 casos el precio es anterior a la activación de la fuente propia del mínimo, en 6005 coincide y en 1289 es posterior.

| m | Menor techo H(m) | Activación de su fuente |
| ---: | ---: | ---: |
| 7 | 17 | 17 |
| 31 | 41 | 161 |
| 91 | 161 | 137 |

Estos datos son controles finitos. La [familia con techos distintos](TODO_BANDA.md) usa la inyectividad para x<H(x).

La [asignación de cada fuente al mínimo de su precio](EMPAREJAR_FUENTE.md) clasifica los terminales en circuitos y una posible cadena por clase de encuentro.

El [precio relativo](RAZON_PRECIO.md) conduce a dos leyes límite según se elija un terminal o una activación.
