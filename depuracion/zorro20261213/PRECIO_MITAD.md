# Ratón, Leonas, Cigarras y Vicuñas · Dos recorridos para H(m)<2m

17 de diciembre de 2026 · C181, B172 y A171 · [Rango del precio](RANGO_PRECIO.md) · [Evidencia](evidencia_precio_mitad.txt)

Para T(x)=x/2 en pares y (3x+1)/2 en impares positivos, usar la red P,D,R,V y el precio H de la primera conexión con algún entero menor. Dados n≥0, c=24n+17, M=c−1, p=16n+11 y d=18n+13, el siguiente procedimiento devuelve exactamente el terminal perdido en c con H(m)<2m, si lo hay. No requiere construir la red.

## Regla

Orientar D de x a (3x+1)/4 si x>1 es 1 módulo 4. Orientar R al revés, de x a (3x+1)/2 cuando x es impar. Exigir ambos extremos en [1,M]. Sea F(x)=3ʳv para x+1=2ʳv con v impar. Llamar vivo a un vértice x cuando

    M<2x,    x impar,    F(x)≡3 mod 4,    x≡1 mod 4 ⇒ 2M<3x+1.

- Desde d seguir las aristas hacia delante. Desde p seguirlas hacia atrás.
- Si se visita un vértice que no está vivo, devolver cero para esa rama. Si no hay siguiente arista, devolver el menor vértice visitado.
- Si las dos respuestas son iguales, no hay pérdida de precio relativo menor que dos. En otro caso devolver la mayor.

[precio_mitad.py](precio_mitad.py) conserva además los exponentes de 2 y 3 en la pendiente del mínimo respecto de c.

    python3 -B precio_mitad.py --indice 9926

## Demostración

La cifra de una rama será el mínimo de su componente si supera M/2 y cero en caso contrario. Para un vértice que no está vivo existe un camino hasta M/2 o menos. Esto es inmediato si ya está en esa zona. En los demás casos se usa P, V o D respectivamente. En un vértice vivo, todas las aristas incidentes proceden de D o R. No caben inversas P,V. Hay a lo sumo una entrada, pues los destinos de D son 1 módulo 3 y los de R orientada son 2 módulo 3. Hay a lo sumo una salida porque D sólo se admite en un vértice vivo cuando su salida R ya no cabe. Son los lemas de [AristasMitad](AristasMitad.lean).

El vértice d carece de entrada porque su predecesor por D sería c. El vértice p carece de salida porque su siguiente por R sería c. Por tanto ninguno de los recorridos puede repetirse antes de parar. En la primera repetición de un vértice vivo, la unicidad de su arista en la dirección contraria fuerza una repetición anterior o una arista en el extremo que carecía de ella. El intervalo es finito, así que se termina.

Si se agotaron las aristas sin salir de los vivos, la lista es toda la componente. En efecto las dos aristas posibles de cada vértice interior ya están en el camino y los extremos no admiten otras. [CaminoMitad](CaminoMitad.lean) lo formaliza mediante un conjunto que contiene el camino y que, agotados los extremos, es invariante bajo cualquier paso de la red.

En consecuencia cada respuesta es la cifra de su rama. Por la [comparación de los mínimos](RAZON_PRECIO.md), si los mínimos reales son distintos se pierde el mayor. Como M es par, 2m>M equivale a 2m>c. Las cifras iguales incluyen el caso de dos mínimos distintos que están ambos por debajo del corte. [PrecioMitad](PrecioMitad.lean) certifica esta última comparación incluso con cierres.

El [control](control_precio_mitad.py) coteja las dos cifras con las uniones de fuentes en las primeras 200000 activaciones y, hasta n=16384, también con la red completa y las ganancias por marcas. Encuentra 146322 pérdidas en el intervalo, con 646572 visitas totales y a lo sumo 15 por activación en esta muestra. La terminación por finitud está razonada por escrito. Lean certifica los lemas locales, el mínimo del camino completo y la comparación de las cifras.
