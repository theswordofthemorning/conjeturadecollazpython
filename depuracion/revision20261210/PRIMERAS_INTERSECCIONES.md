# Vicuñas. La primera baldosa común de dos trayectorias

Dos orígenes a y b se cruzan si Tⁱ(a)=Tʲ(b) para algunos i,j≥0. Sus relojes pueden diferir. Desde el encuentro comparten todos los pasos. La relación es transitiva incluso si las órbitas son infinitas. Si a y b se encuentran y b y c también, basta avanzar en la órbita de b hasta que hayan pasado ambas citas. Con el atajo positivo, que todos los pares se crucen equivale a Collatz, porque la órbita de 1 es 1,2,1,… . Para la inducción basta encontrar algún cruce con un origen menor por cada m>1. [Criterio de cobertura](COBERTURA_DE_VISITAS.md#una-partición-que-cubre-todos-los-positivos)

## Por dónde entran dos ramas

La [familia de cuatro orígenes](VENTANAS_SIN_MENORES.md) permite prescribir dos relojes arbitrariamente largos y conocer todas las intersecciones de x con orígenes de hasta 2x dentro de esos relojes. Incluye infinitos x que llegan al 1. Ningún origen menor aparece en la ventana prescrita.

Si una primera cita ocurre después de ambos inicios, los dos predecesores inmediatos son distintos. En el atajo T, un destino y tiene siempre el predecesor 2y. El segundo existe precisamente si y≡2 mod 3 y es (2y−1)/3. En la baldosa 3k+2 confluyen 2k+1 y 6k+4 tras un paso de cada uno. Con ciclos, el argumento vale para cualquier cita que minimice la suma de los relojes. La identidad local y la transitividad están [formalizadas en Lean](VicunasPrimerasIntersecciones.lean).

**Todas las trayectorias encuentran confluencias.** En el mapa sin detener, cualquier entero positivo alcanza un impar q después de sus divisiones iniciales. En el paso siguiente, q y 3q+1 entran por ramas distintas en y=(3q+1)/2. En particular, si se empieza en el propio q, este visitante 3q+1 es mayor. La identidad garantiza una confluencia y explica por qué aún importa buscar un origen menor.

Más aún, una hipotética órbita positiva sin repeticiones tendría infinitas confluencias con visitantes de fuera de la órbita. Hay infinitos pasos impares, pues dividir por dos un entero positivo sólo admite una racha finita. En cada sitio y inmediatamente posterior a un impar, los enteros 2y,4y,8y,… entran por la otra rama. Ninguno puede pertenecer a la órbita inicial. Si perteneciera, daría una segunda visita al mismo y o un predecesor par donde la órbita tuvo uno impar. Cada una de esas ramas entra por primera vez en la órbita en su sitio y, por lo que las ramas correspondientes a distintos y son disjuntas. La existencia de infinitos encuentros es compatible con la hipótesis de fuga. Que en alguna de las confluencias aparezca un origen menor que la semilla es la pregunta de inducción.

En una trayectoria detenida en su primera llegada a 1, las ramas forman un árbol con raíz 1. Dos rutas tienen una primera baldosa común única. Para tres rutas, después de que dos se unen, la tercera puede entrar en su tramo común y desde ese punto se junta con ambas a la vez. Fechas y alturas pueden variar aunque la relación sea la misma.

En el mapa clásico C(x)=3x+1 en impares, C(x)=x/2 en pares, la primera confluencia por dos ramas está en c≡4 mod 6. Para cualquier pareja que llega a 1, si su primera baldosa clásica es c, la primera abreviada vale **c o c/2**. Cada ruta abreviada borra sólo el valor par inmediatamente posterior a un paso impar. Si ambas retienen c, sigue siendo la primera. Si una lo omite, ambas retienen el sucesor c/2, pues su predecesor clásico es par. Sólo una puede omitir c, ya que hay un solo predecesor impar. En este último caso las rutas abreviadas entran por dos ramas diferentes en c/2. En el primero, una de las rutas empieza en c porque dos predecesores clásicos diferentes incluirían el impar. Por ejemplo, desde 3 y 20 la primera baldosa clásica es 10 y la abreviada es 5. Los relojes abreviados son 1 y 2.

## Todas las parejas de un rango

Al contar una sola vez cada semilla entre 2 y 100 000, [51 120 se unen a una ruta menor antes del descenso y 48 879 al descender](PRIMERA_UNION_CON_MENORES.md). La espera más larga es de 135 pasos.

Para 1≤a<b≤100000 se verificó que las 100000 trayectorias llegan a 1. Entre sus **4 999 950 000** parejas, 6 835 146 tienen su primer sitio abreviado en uno de los dos orígenes y 4 993 114 854 llegan por dos ramas distintas. Hay 21 327 primeras baldosas distintas de este segundo tipo. Las cinco que reúnen más parejas por dos ramas son las siguientes.

| Baldosa abreviada | Parejas por dos ramas |
|---:|---:|
| 20 | 2 195 432 388 |
| 8 | 586 174 979 |
| 11 | 483 015 288 |
| 182 | 159 851 180 |
| 29 | 105 579 450 |

En el 20, 47 646 orígenes llegan por el 13 y 46 078 por el 40. Cada origen de un grupo se reúne allí por primera vez con cada origen del otro. El producto explica por sí solo el 43,9091 % de **todas** las parejas del rango. El porcentaje depende de qué orígenes se eligen y de dónde se detienen. La forma 3k+2 de las confluencias vale a cualquier escala.

Si además los dos niños deben pisar la baldosa al mismo tiempo, cambia la cuenta. Para dos orígenes convergentes, sean τ(a) y τ(b) sus respectivos tiempos hasta 1. Si su primer encuentro se produce en los relojes i y j, entonces i−j=τ(a)−τ(b), porque a los dos les queda el mismo trayecto hasta 1. Coinciden al mismo reloj dentro de ambas rutas detenidas exactamente cuando τ(a)=τ(b). Si se permite continuar en el ciclo usual, basta y es necesario que los dos tiempos sean congruentes módulo la longitud del ciclo. En el atajo, el ciclo 1,2 tiene longitud dos. En el clásico, el ciclo 1,4,2 tiene longitud tres. Así se obtienen las cuentas sumando binomiales de los tamaños de las clases de tiempo o de fase.

| Relojes para los 100000 orígenes | Atajo | Clásico |
|---|---:|---:|
| Misma baldosa en cualquier par de relojes | 4 999 950 000 | 4 999 950 000 |
| Misma baldosa al mismo reloj hasta la primera llegada a 1 de ambos caminos, sin prolongar ninguno | 50 129 732 | 34 846 246 |
| Misma baldosa al mismo reloj, permitiendo continuar en el ciclo | 2 500 017 600 | 1 666 617 421 |

Para contar, sea S(y) el número de semillas que pasan por y antes de terminar, incluida la propia y si está entre las semillas. El número de parejas cuyo primer encuentro está en y vale

    binom(S(y),2) − Σ_{w hijo de y} binom(S(w),2).

Otra cuenta usa el árbol clásico y traslada de c a c/2 las parejas que entran por el predecesor impar en una rama y por la par o desde el propio c en la otra. Coinciden los dos histogramas completos. Hasta 128 semillas se recorrieron además las parejas una a una en ambos mapas. El [cotejo](cotejar_primeras_intersecciones.py) y la [salida](evidencia_primeras_intersecciones.txt) recogen los tamaños, los bordes 1 y 2 y las dos definiciones de paso. Los certificados de [alumnos con el mismo reloj](../revision20261209/ALUMNOS_SINCRONOS.md) y de [visitas antes del descenso](COBERTURA_DE_VISITAS.md) imponen condiciones adicionales. Para este censo basta coincidir en un valor.
