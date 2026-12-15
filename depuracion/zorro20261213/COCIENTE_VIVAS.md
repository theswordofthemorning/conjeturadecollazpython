# Ratón y Leonas · Garantía de enlace en cualquier corte desde 30

15 de diciembre de 2026 · [Tabla de partida](ENLACES_POSTERIORES.md) · [Prueba general](CocienteVivas.lean) · [Aplicación](GarantiaTreinta.lean) · [Cota anterior del 4 %](RECUPERA_FRACCION.md)

En el corte H≥30, de las clases de los 6800 padres que han mantenido la pendiente al menos uno en cada prefijo, **al menos el 6,76 % ya tenía una visita afín de un menor hasta el paso 30 inclusive**. Los enlaces de 26 a 30 añaden al menos un 25 % al número de enlaces heredados de 25 en esa misma población. Se trata de cotas para cada horizonte finito.

| Cantidad en la misma población de tamaño A | Garantía en todo H≥30 |
|---|---:|
| B con enlace hasta 25 | B ≥ 5,40 % de A |
| C con enlace hasta 30 | C ≥ 6,76 % de A |
| Enlaces adicionales de 26 a 30 | C−B ≥ 1,35 % de A |
| Ganancia respecto de los anteriores | C−B ≥ 25 % de B |

Cada desigualdad se verifica por separado. Restar dos cotas inferiores no acota la diferencia. El paso del antiguo 4 % al 5,40 % aprovecha mejor la información anterior. La ganancia de 1,35 puntos mide el efecto de ampliar la regla. En 25 a 29 los [recuentos directos](ENLACES_POSTERIORES.md#quiénes-siguen-arriba) ya superan el 6,76 % con el plazo disponible en cada caso.

## Un cociente válido para cualquier longitud

Con el [mismo mapa, peso y unidad](ENLACES_POSTERIORES.md#quiénes-siguen-arriba), V(h,w,k) cuenta palabras de k pasos que se mantienen en pie desde el estado (h,w), incluido éste. Es cero si 3ʷ<2ʰ. En caso contrario vale uno en k=0 y se suman las dos continuaciones de pesos w y w+1 para k>0. Cada palabra da un resto del parámetro porque el traslado al leer una cifra tiene pendiente impar en el sitio de llegada.

Tomar p≥q>0 con 2^(p+q)≤3ᵖ, d=p+q y Z(h,w)=max(0,dw−ph). El [teorema cociente](CocienteVivas.lean) da para todos h,w,k naturales

    q Z(h,w) V(h,w+1,k) ≤ p Z(h,w+1) V(h,w,k).

Si z=Z(h,w) es cero, la desigualdad es inmediata. Si z>0, el estado es admisible elevando las potencias a d. También lo es su vecino superior. En longitud cero sirve p≥q. Para avanzar una letra, llamar a,b,c a las cantidades del nivel h+1 para los pesos w,w+1,w+2 con la longitud restante. Las distancias respectivas son max(0,z−p), z+q, z+q+d. Por inducción,

    q max(0,z−p)b ≤ p(z+q)a,      q(z+q)c ≤ p(z+q+d)b.

Sumando p(z+q)b a la primera se obtiene dzb≤p(z+q)(a+b). Con la segunda,

    (z+q)qz(b+c) ≤ z[q(z+q)+p(z+q+d)]b
                 = (z+d)dzb
                 ≤ (z+d)p(z+q)(a+b).

Dividir por z+q termina la inducción. Recortar las distancias negativas a cero conserva la primera desigualdad aunque uno de los estados se encuentre al borde del descenso.

## De los pesos a los orígenes

En 30 se usan las tres columnas por peso de la [tabla externa](pesos_posteriores_20261215.jsonl). En 31 y 32 se prolonga cada clase sin buscar ninguna visita nueva. Cada columna se reparte a los dos pesos posibles y se borran las ramas que caen. En 32 resultan 145771975 clases, 14585388 con visita hasta 25 y 23576774 con visita hasta 30. Para H=32+k cada celda de peso w se multiplica por el mismo V(32,w,k).

Se eligen p=171, q=100, con 2²⁷¹≤3¹⁷¹. Los pesos van del 21 al 32 y las distancias son positivas. El cociente prueba que V(32,w,k) dividido por

    L(w) = (271w−171·32) 171^(w−21) 100^(32−w)

es decreciente en sentido amplio. Por tanto basta comprobar las cuatro desigualdades en cada suma parcial de las filas de peso 21 a i ponderadas por L(w). En efecto, una sucesión no negativa decreciente es suma de indicadores de prefijos multiplicados por sus caídas sucesivas, incluyendo la caída final a cero. El [cálculo con fracciones](evidencia_posteriores.txt) da los mínimos y el peso del último sumando. Para la ganancia relativa el mínimo se logra en 28.

Lean comprueba directamente las desigualdades lineales de los once pares vecinos y su consecuencia para las tres sumas. En [GarantiaTreinta](GarantiaTreinta.lean) se verifican también los dos repartos y los casos 30 y 31. Con FraccionEnPie en LEAN_PATH compilar en orden CocienteVivas y GarantiaTreinta. En Lean 4.32.2 los listados de axiomas de cociente, desde32 y desde30 sólo usan propext, Classical.choice y Quot.sound. El origen de los coeficientes de 30 en los 6800 padres se contrastó por dos programas externos.

**Límite.** La garantía conjunta permite que queden orígenes sin enlazar. Tampoco da una fracción mínima para cada padre por separado. El [criterio individual](CIERRE_FECHAS.md) requiere que todos tengan alguna fecha.
