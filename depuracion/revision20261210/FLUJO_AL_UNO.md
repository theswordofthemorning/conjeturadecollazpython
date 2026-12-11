# Vicuñas. Cuánta masa llega al 1

La imagen de Omar del río que alcanza el mar se puede expresar en la red de los enteros. Damos a cada origen una masa estrictamente positiva. Cuando dos rutas llegan al mismo sitio al mismo tiempo, sus masas se suman. Una ruta que ya llegó a 1 se queda allí. La red conserva la masa y la cuestión es si toda ella acaba en 1.

En el atajo positivo absorbente, defina w(n)=1/(2·4ᵏ) para 2ᵏ≤n<2ᵏ⁺¹. La octava k tiene masa 2⁻ᵏ⁻¹ y la suma de las masas es uno. Sean pₜ(y) las masas después de t pasos desde esta distribución. Se mantiene pₜ₊₁(1)=pₜ(1)+pₜ(2). Para y>1 se recibe pₜ(2y), más pₜ((2y−1)/3) cuando y≡2 mod 3 e y>2. Estas dos entradas son las [ramas de una confluencia](PRIMERAS_INTERSECCIONES.md).

La masa fuera de 1 a tiempo t es exactamente la suma de w(n) sobre los n que todavía no han llegado. Por continuidad de la medida en conjuntos decrecientes, su límite es la masa de los orígenes que nunca llegan. Si el límite es cero, cada entero llega, pues una sola excepción conservaría al menos su peso w(n)>0. Con esta distribución una afirmación de masa completa sí da una conclusión individual. La densidad natural asigna peso cero a una excepción aislada.

También se puede medir sólo si dos trayectorias se reúnen. Elija dos orígenes independientes con la ley w y sea q la probabilidad de que jamás compartan baldosa a ningún par de relojes. Como la confluencia es una relación de equivalencia, 1−q es la suma de los cuadrados de las masas de sus clases. Si u es la masa total fuera de la cuenca de 1, entonces

    2u(1−u) ≤ q ≤ 2u−u².

La cota inferior cuenta las parejas con exactamente un origen en esa cuenca. Para la superior basta descontar las parejas con ambos dentro. Como w(1)=1/2, se tiene u≤1/2 y por ello u≤q. Hacer tender a uno la probabilidad de encontrar una confluencia en plazos crecientes bajo esta misma ley bastaría para todos los enteros. El censo uniforme de un rango finito usa otra distribución.

## Balance por alturas

En una caja de 1 a B=2ᴷ−1 se detiene una trayectoria al llegar a 1, salir de la caja o repetir un valor anterior dentro de ella. Llámense A(B), E(B), C(B) las masas totales correspondientes. Se asigna a E(B) la masa inicial de los orígenes mayores que B, exactamente 2⁻ᴷ. La igualdad A+E+C=1 es exacta. A y C crecen al ampliar la caja y E decrece. Toda órbita que llega a 1 o entra en otro ciclo queda reconocida cuando B incluye sus valores hasta ese momento. Una órbita que nunca repite tiende a infinito, porque sólo dispone de finitos enteros bajo cada techo. Por tanto los límites de A, E y C son las masas de los convergentes, de los que escapan a infinito y de los que desembocan en otros ciclos, respectivamente. Los límites se refieren a la misma distribución inicial fija.

Para cualquier M≤B, si E(B)+C(B)<w(M), ya está certificada la llegada a 1 de cada origen ≤M dentro de la caja. En B=4095 el 27 todavía sale de la caja, mientras que en B=65535 se certifican todos los orígenes anteriores a 703. La salida por una frontera finita puede ser transitoria.

También vale un criterio para excluir fugas. Para cualquier función creciente V≥0 con V(n)→∞, si en una sucesión de tiempos no acotada la suma Σᵧ V(y)pₜ(y) se mantiene bajo una constante común, ningún origen puede escapar. Una trayectoria divergente desde n aportaría el término w(n)V(Tᵗ(n))→∞. Este criterio permitiría aplicar una estimación de transporte si se obtiene para la dinámica aritmética. Aún faltan tal estimación y la exclusión de otros ciclos. [Criterio previo de Perdices](../perdices20261007/MINIMOS.md) y [lectura de Navier–Stokes](../revision20261209/LECTURAS.md#navierstokes)

En B=262143 la masa de salida es 90685/4294967296 y la masa asignada a otros ciclos es cero. Es un balance de esa caja. Se clasificaron exactamente todas las semillas y hasta B=255 se cotejó con el transporte directo de masa durante B pasos. Tras esos pasos, toda masa viva dentro de la caja está en un ciclo. [Programa](cotejar_flujo_al_uno.py) y [evidencia](evidencia_flujo_al_uno.txt).
