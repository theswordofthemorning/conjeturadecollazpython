# Clases finitas sin imponer fecha de reunión

[Marcas con plazo](NUEVAS_MARCAS.md) · [Barrera física](MAS_DEL_DOBLE.md) · [Defecto en Lean](DefectoMarca.lean) · [Finitud en Lean](ClasesFinitas.lean) · [Descenso en Lean](Representantes.lean)

En el atajo positivo T(x)=x/2 si x es par y (3x+1)/2 si es impar, sea sₜ(x) el número de entradas impares en los pasos 0,…,t−1. El reloj sigue después de alcanzar 1. Para b≥1, tanto 2^(2b−1)−1 como 2^(2b)−1 pasan por U(b)=(9^b−1)/8 tres pasos después de sus respectivas cimas. Los tiempos de esta nota parten de U(b). Escribimos

    x_b(t) = T^t U(b),   q_b(t) = 2b+sₜ(U(b)),   marca_b(t) = (x_b(t),q_b(t)).

Decimos que i y b comparten clase si sus marcas coinciden a alguna fecha t≥0 común. La igualdad persiste al avanzar, luego esto es una equivalencia. Llamamos principal al mínimo positivo de cada clase. Se trata de afirmaciones deterministas.

**Cada clase es finita, incluso si nunca visita 1.** Para cada i existe k tal que todos sus miembros b satisfacen 2b≤2i+k y ya tienen la misma marca en k que i. No se obtiene un algoritmo general para hallar k a partir de i. Cuando i llega a 1 sí se obtiene una lista completa mediante un corte explícito.

## Una condición de descenso con infinitos representantes

Hay infinitos principales. Dado n, la unión de las clases de 1,…,n es finita. Tome cualquier índice fuera de esa unión y luego el menor de su clase. Supera n y su marca seguirá siendo nueva a toda fecha. La [estimación con plazo](NUEVAS_MARCAS.md#el-borde-de-un-período) deja a lo sumo O(X/√log X) principales en cualquier intervalo de X≥2 índices. A la vez, las clases finitas tienen tamaños no acotados. La [construcción por bits](NUEVAS_MARCAS.md#rachas-de-descensos-en-una-clase-prescrita) da para cada L una progresión de inicios de bloques de L+1 índices consecutivos en una sola clase. Los últimos L nunca son principales. Se puede prescribir cualquier resto del inicio módulo 2^r.

**Todos los Mersenne de exponente positivo llegan a 1 si y sólo si para cada principal b>1 existe otro principal i<b con x_i(t)=x_b(u) para algún par de tiempos t,u≥0.** En la ida basta i=1. En la vuelta se usa inducción fuerte. Un índice no principal comparte marca con su mínimo y un principal tiene la cita física postulada. En ambos casos la llegada del menor se transmite porque los futuros coinciden. [Representantes.lean](Representantes.lean) prueba la infinitud, la reducción y el test finito de principalidad para los que llegan. Las dos estimaciones de distribución usan resultados escritos anteriores.

## El error acumulado antes de un encuentro

Para un tramo de t pasos, «simple» significa que las entradas 0,…,t−1 son distintas. Su extremo t es libre. Por [SumaMarcas.lean](SumaMarcas.lean), si todas esas entradas son ≥2^(100m) con m≥0 entero, entonces

    Σ_{j<t} 1/T^j(x) ≤ C·2^(−m),     C = 206·2^99.

La constante es holgada. Para k=100r, sobre 0≤x<2^k se tiene Σ 2^sₖ(x)=3^k. Al extender un bit cada par de levantamientos multiplica la contribución por tres. Hay a lo sumo 2^(99r) entradas con sₖ≥60r por 3^100≤2^159. Las demás tienen imagen menor que 2·2^(99r) por el [intervalo afín](PodaMersenne.lean) y 3^60≤2^99. Hay a lo sumo 3·2^(99r) imágenes distintas. Las visitas por debajo de 2^k que aún están dentro del tramo después de k pasos tienen imágenes distintas. Se añaden como máximo k posiciones finales, obteniendo 103·2^(99r) visitas en total. Se suma en las bandas [2^(100r),2^(100(r+1))) para r≥m. Es una versión finita del argumento de [Perdices](../perdices20261007/COLISIONES.md).

Usamos una coordenada ajustada al valor de partida,

    A_b(t) = ln[2^t (8x_b(t)+1) / 3^q_b(t)].

Arranca en cero. En una entrada x par el factor dentro del logaritmo se multiplica por 1+1/(8x+1) y en una impar por 1+7/(3(8x+1)). Cada incremento es positivo y ≤1/x. Por tanto A_b(t)≤C·2^(−m) en el tramo anterior. En una trayectoria que repite un sitio, cada vuelta suma una constante positiva y el ajuste crece sin cota. Dos marcas iguales a una misma fecha tienen idéntico ajuste. [ProductoMarcas.lean](ProductoMarcas.lean).

## Por qué hay última fecha de primera reunión

Fije i. En una primera igualdad de marcas a fecha t no hubo siquiera igualdad de sitios con reloj común j<t. De haberla, desde j se sumarían los mismos impares a ambos pesos y ya serían iguales en j. Se consideran dos casos.

1. **La órbita de i repite un sitio.** Para primeras reuniones suficientemente tardías el prefijo de i ya repite. El de b debe ser simple. Si ambos repitieran, en t−1 ambos estarían en ciclos, de períodos p y q. La igualdad en t se propagaría hasta t−1+pq y daría igualdad en t−1. Ahora A_b(t)≤C, mientras A_i(t) supera C para todo t suficientemente grande.
2. **La órbita de i es inyectiva.** Cada b que se reúne con i también tiene órbita inyectiva, pues comparte su cola. Fije un entero y. Si nunca se reúne con i, no puede aparecer antes de la cita. En otro caso fije una vez T^r y=x_i(s). Si x_b(j)=y con j<t, entonces x_b(j+r)=x_i(s). Avanzando t−j pasos y usando la cita en t se obtiene x_i(t+r)=x_i(s+t−j). Por inyectividad j+r=s. Así t≤s por minimalidad. Para cualquier altura H se excluyen de este modo, con una sola fecha de corte, todas las entradas y<H de todos los prefijos que se reúnen por primera vez más tarde. Elija m con C·2^(−m)<A_i(1) y use H=2^(100m). Para esas citas tardías resultaría A_b(t)<A_i(1)≤A_i(t).

En consecuencia existe un máximo k de las primeras fechas. En k la igualdad de pesos da 2b≤2i+k. Esto prueba la finitud. El segundo caso usa decisiones de existencia sobre encuentros de enteros individuales. Ahí se pierde la efectividad. [plazo_clase y clase_finita](ClasesFinitas.lean).

## Una clase completa cuando se conoce una llegada

Para una visita a 1 en t ponga D=2q_b(t)−t. Es constante en todas las visitas porque una vuelta consume dos pasos y un impar. El [recorte de la llegada](DefectoMarca.lean) da para la primera fecha τ

    5τ+13 ≤ 16b+8s_τ(U(b)),    τ+13 ≤ 4D,    4b+13 ≤ 5D.

En efecto, el [lema de truncamiento](PlazoPotencia.lean) da 2^(5τ)≤2^(8s_τ+2) U(b)^5 y 2^15 U(b)^5≤2^(16b). Para la última desigualdad use 4b≤τ+D. En particular D≥4. El índice 1 tiene D=4 y es el único posible con ese defecto.

Si i llega con defecto D, **b está en su clase si y sólo si llega con el mismo D**. Una marca común se conserva hasta una visita simultánea a 1. En sentido inverso, τ y D tienen la misma paridad, así que basta comparar a fecha F=4D+(D mod 2). Para toda la clase se prueban únicamente 1≤b≤⌊(5D−13)/4⌋. En F basta verificar x_b(F)=1 y 2q_b(F)=F+D. No hay que suponer por adelantado que b llegue.

La [regla de la primera fecha](FECHAS_DE_MARCA.md) reduce el plazo y fija τ para cada clase no vacía de D≤14 260 579 892.

## Conteos exactos

[Control](control_clases_marca.py) · [Cotejo pequeño](evidencia_clases_marca.txt) · [Clases hasta 14256](evidencia_clases_grandes.txt)

Con D≤14256 se agota el rectángulo 1≤b≤17816, τ≤57011. Hay 3599 índices en 111 clases no vacías. El tamaño máximo es 143, alcanzado en D=6743. Los 14217 índices restantes carecen de defecto en ese rango. No se infiere que carezcan de llegada. El barrido tabula tramos de paridades y contrasta con pasos individuales los primeros 156 índices, el extremo superior y los miembros de las clases seleccionadas. La salida incluye la huella de las filas ordenadas y las muestras completas.

En el [primer encuentro de 7093 y 7094](MAS_DEL_DOBLE.md#el-primer-encuentro-del-ejemplo), b=3547 encuentra a i=12 en 470 con relojes distintos. Ahora se sabe que ambos son principales. D=75 sólo contiene 12. D=14256 contiene exactamente 104 miembros, con mínimo 3547, máximo 3671 y primera llegada común 54428. Falta, por ejemplo, 3557. Ningún plazo común hará coincidir las marcas de 12 y 3547.

Para reproducir el conteo grande desde esta carpeta se usa

    python3 -B control_clases_marca.py --defecto 14256 --ancho 17 --cotejo 156 --muestras 4 5 19 75 90 14256

El [guion de clases](comprobar_clases.sh) se llama desde [comprobar_ocho.sh](comprobar_ocho.sh). Por defecto compila DefectoMarca, FechasMarca y DesfaseMarca y coteja las salidas pequeñas. Con COMPROBAR_FINITAS=1 compila además SumaMarcas, ProductoMarcas, ClasesFinitas, Representantes, DesfasesAislados, DesfaseInverso y DensidadAdelantos, usando la Mathlib ya construida en ../gao20260920/formal. La comprobación local usó Lean 4.32.2 y revisó los axiomas sin sorryAx.
