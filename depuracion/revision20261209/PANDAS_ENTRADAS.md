# Pandas. El residuo hasta la primera entrada baja

En el mapa abreviado T(x)=x/2 para x par y (3x+1)/2 para x impar, considere un tramo finito con entradas distintas mayores que 1. El extremo puede repetir. Escribimos ρ para el producto de 1+1/(3x) en sus entradas impares. Los límites siguientes son deterministas. El valor de 4/3 para el dominio abreviado ya figura en el trabajo de Nikzad, Frinkle y Bagherzadeh con otra evidencia. Aquí se busca una prueba local reproducible. [Antecedentes y certificado anterior](PANDAS_MINIMOS_SUFIJO.md).

## Cobertura y resultado global

Sean B=3·2¹⁷, U=3·2²², V=3·2³¹. El [censo de la base](verificar_residuo_dos.py) da p=2⁶¹/(993·3³²) como máximo de las primeras llegadas de x<B. Desde [B,U) hay descensos hasta la mitad con a lo sumo 195 impares por bloque. En [U,V) el [verificador entero](cubrir_mitades.cpp) particiona por prefijos binarios de longitud máxima d. En una clase r módulo 2ᵗ la imagen a t pasos es f(r)+3ᵒ(x−r)/2ᵗ. Si su mínimo ya está a lo sumo en su mitad y 2·3ᵒ≤2ᵗ, vale en toda la clase. Los restantes se comprueban uno por uno, hasta observar una imagen ≤x/2. El peor bloque puede incluir pasos posteriores al primer descenso. Los saltos tabulados de w pasos usan exactamente la misma identidad afín y comprueban el límite de la multiplicación antes de efectuarla. La profundidad d≤25, w≤16 y x inicial <2³⁵ mantienen las imágenes del árbol y de su tabla dentro de 64 bits.

| d | w | Clases completas | Inicios agrupados | Individuales | Máximo certificado |
|---:|---:|---:|---:|---:|---:|
|23|12|53 831|6 095 134 416|334 733 616|301|
|24|11|131 998|6 125 091 877|304 776 155|298|

Como V=512U y U=32B, nueve bloques a partir del primer valor <V y cinco a partir del primero <U bastan. Se trunca cada recorrido al primer cruce del corte correspondiente, también si el tramo acaba antes. Cada impar cuesta a lo sumo 1/(3U) o 1/(3B) hasta el cruce respectivo. Sea M=9·298/(3U)+5·195/(3B). La recurrencia de mínimos del [certificado anterior](PANDAS_MINIMOS_SUFIJO.md) con K=31 da log ρ_alto<172/1000 antes de caer bajo V. Así ρ≤p·exp(172/1000+M)<3/2. Vale también para tramos ordinarios simples positivos por la agrupación y el caso de salida de 1 demostrados allí. Para dos tramos abreviados de igual altura clásica y extremo común, la potencia de seis de Pandas queda entre 1/6 y 6 cuando a≤b≤4a. Por tanto coinciden ambos contadores.

Entre los 131072 valores z coprimos con 3 en [B/2,B), exactamente 29644 satisfacen la prueba suficiente ρ(z)·F<4/3, con F el mayorante racional de exp(172/1000+M) del programa. La cuenta es sobre valores de entrada con igual peso. Los restantes siguen sin clasificar por este criterio. Toda entrada así es posible desde arriba, tomando y=(2ʲz−1)/3 para un j grande que haga entero a y. Desde y se llega por divisiones a z y 2z≥B.

## Descontar un coste por impar

Pónganse X=3·2³⁹, δ=1/(3X), L=2³⁵. En el tramo alto se resta δ por impar y se traslada el coste mediante Φ*(x)=max(Φ(x)−Φ(X),0), con Φ(x)=−log(1−2/x). Se suma Φ*(inicio)−Φ*(fin). El término de borde que recupera el coste físico es ≤2/(V/2−2). Un par tiene coste trasladado ≤0. Un impar ≥X tiene coste físico ≤δ y ambos potenciales recortados son cero. Para V≤x<X y cualquier prefijo de palabra, el traslado recortado es a lo sumo el anterior sin recorte, porque Φ(x)≥Φ(X). Si la carga del mínimo de sufijo es positiva, empieza en impar. Caben m=⌊log₂(x/3)⌋ pasos salvo en las posiciones finales reservadas. Con D=minₜ(2gₜ+cₜ−2)/gₜ del certificado anterior y gₜx+cₜ la imagen tras t pasos, se obtiene una carga ≤(D−δ(x−2))₊/(x−2), donde t recorre 1,…,m. Aquí 0<D≤1. Sólo intervienen las franjas 31≤m≤38.

Se integra sobre 0≤u≤1 el indicador de δ(x−2)<u<D. En la capa [j/32,(j+1)/32], la supervivencia virtual desde 2−j/32 mayoriza el indicador D>u. Escribiendo a=2ᵐ⁻³, x=ia+r con 24≤i<48 y 0≤r<a, el peso aplicable después de extraer 2⁻ᵐ es

    (8/i) · max(0,(j+1)/32 − max(j/32,(ia−2)/(3X))).

Para una clase ternaria excluida c, se suman por h=i mod 8 los pesos con i≢c mod 3. Se toman los t pesos de h mayores y se maximiza sobre c. Esto da W(m,j,t), pues los ocho residuos h producen ocho continuaciones binarias distintas después de fijar el prefijo de m−3 bits. El redondeo superior de la rejilla del certificado anterior da n(m,j,t) prefijos con t continuaciones supervivientes a tres pasos. Se verifica en ambos sentidos. La frontera de palabras cortas y el único impar divisible por 3 aportan como antes 65/V, antes de corregir el denominador. El presupuesto descontado total es

    H = 2/(V/2−2) + V/(V−2) · [65/V + Σ 2⁻ᵐ n(m,j,t) W(m,j,t)] < 537/10000.

Para N≤L impares en el tramo por encima de V, C=p·exp(H+δL+M) satisface 1/C−3/4>1/4096. El programa mayoriza cada exponencial por la suma hasta grado 6 más (t⁷/7!)/(1−t/8). Todo tramo con como máximo L impares en total cumple la misma desigualdad.

## Qué tendría que pasar para superar el presupuesto

Para un tramo que termina en z≥1, sean xᵢ sus entradas impares en orden hacia atrás. Sᵢ cuenta todos los pasos abreviados entre xᵢ y z, incluidos los pares finales. Sea Dᵢ=Σ_{h=1}^i 3^(h−1)/2^(S_h). La identidad inversa 3^i xᵢ/2^(Sᵢ)=z−Dᵢ da ρ=z/(z−Dᵢ) en este sufijo. Los pasos pares antes de xᵢ no alteran el producto. La identidad se verifica componiendo las transformaciones afines, incluso con extremo par.

Si hay más de L impares, el último bloque de L satisface (z−D_L)/z−3/4>1/4096. Si además 2i−Sᵢ≤14 000 000 000 para cada i>L, la suma geométrica restante es a lo sumo 2^(14 000 000 000)·(3/4)^L. Es ≤2⁻¹²≤z/4096 porque 2⁷3¹⁷<4¹⁷ y 7⌊L/17⌋≥14 000 000 012. De ahí ρ<4/3. La condición necesaria para incumplir la cota tiene por tanto dos partes, i>L y Sᵢ−2i<−14 000 000 000 en algún sufijo. Carga baja por sí sola es compatible con residuos pequeños, incluso al fijar la primera entrada. [Prueba condicionada a Weaver](FRONTERA_CARGA.md).

En la primera entrada z=250817 por debajo de B, la cola hasta 1 tiene E=88, O=44, λ=0. Para el prefijo que termina en z se necesita exactamente Dₘ<z(1−3ρ(z)/4)=4961175335659339017975995/328256967394537077627 para que el residuo completo sea <4/3. Es aproximadamente 15113,69. El extremo del criterio general anterior es 1 si se aplica al trayecto completo.

Desde la raíz, ejecutar `python3 -B depuracion/revision20261209/verificar_entradas.py` con Python 3 y un compilador C++17. El programa verifica ambos recuentos, los pesos por los 256 subconjuntos, las identidades en tramos de prueba y las desigualdades racionales. [Núcleos Lean](PandasEntradas.lean). La cobertura y su enlace con las trayectorias tienen prueba escrita y verificación entera. La demostración local uniforme de 4/3 para todas las primeras llegadas sigue pendiente.
