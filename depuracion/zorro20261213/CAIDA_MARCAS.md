# Ratón, Leonas, Cigarras y Vicuñas · Mínimos con caída garantizada bajo un techo de potencia

17 de diciembre de 2026 · C141, B132 y A131 · [Regreso rápido](REGRESO_RAPIDO.md) · [Cota explícita anterior](EXCURSION_MARCAS.md) · [Evidencia](evidencia_caida_marcas.txt)

Usar T en los positivos, x/2 en pares y (3x+1)/2 en impares, prolongado tras 1. Para todo entero X suficientemente grande hay **más de X^0,85394455 orígenes distintos** 1<m≤X que cumplen las dos propiedades siguientes.

- Cualquier camino de m a un entero positivo menor por las cuatro bajadas de la [red](DETECTOR_TECHO.md) y sus inversas pasa por un valor mayor que X^1,12.
- La primera caída estricta de la órbita de T ocurre **antes de X^0,21000564 pasos**.

La cuenta y el plazo mejoran asintóticamente los exponentes 0,85 y 0,215 de la [construcción anterior](EXCURSION_MARCAS.md), que conserva la ventaja de un inicio explícito X≥2^131072. Se demuestra por escrito la parte asintótica y se certifican por intervalos racionales los márgenes de los exponentes. Lean verifica la transferencia finita de marcas con regreso a mínimos con plazo. Se utiliza sólo la construcción inferior de regresos rápidos, sin depender de la constante c de la cola ternaria.

## Transferencia finita

Fijar M≥X≥1, un nivel Y y un plazo h. Un índice u cuenta si algún origen hasta X tiene primera marca exterior z=27u+20 y si desde z se alcanza [1,Y] en a lo sumo h pasos. Aquí incluso se puede omitir el límite de fecha de llegada a la marca. La cuenta Wₕ del [regreso rápido](REGRESO_RAPIDO.md) impone la restricción más fuerte de llegar y regresar en h pasos en total.

Supóngase que hay al menos k+c+b índices distintos. Elegir enteros l,W,q,n con

    Y<2ˡ,   M A(l)+2·4ˡ<M(b+1),
    9(M+1)≤2·2^W,   3^q≤2^W,
    D(W,q)+(c+1)(3W²+W(W+1))<(c+1)n,

con las sumas A y D de [esperas de marcas](ESPERA_MARCAS.md). Entonces existen al menos k mínimos Y<m≤X bajo M con una caída en fecha estrictamente menor que n+W+2+h.

En efecto, cada índice admite un mínimo y dos índices distintos no comparten mínimo. La primera desigualdad de conteo excluye b+1 mínimos pequeños. La última excluye c+1 índices cuyos mínimos tardan al menos n+W en llegar al evento. En los demás la visita llega dos pasos después del evento, y desde allí el regreso se reproduce hasta un valor ≤Y<m. [SeleccionMarcas](SeleccionMarcas.lean) comprueba la elección, la separación y la eliminación de excepciones. [CaidaMarcas.transferir](CaidaMarcas.lean) combina las dos pérdidas y el regreso. La conclusión formal da una fecha con caída, lo que acota la primera.

## Equilibrar la pérdida de mínimos pequeños

Tomar λ=3/25, M=⌊X^(1+λ)⌋, h=⌊log₂ X⌋, β=H₂(log₃ 2). A partir de aquí q designa el exponente de Y y F(q) el máximo de la [función de dos bloques](REGRESO_RAPIDO.md) a λ fijo. Elegir la raíz de

    F(q)=βq,      0,8989310864<q<0,8989310865.

En este intervalo se cumplen las dos condiciones de régimen de la prueba de regresos rápidos. El máximo en t es interior, único y tiene segunda derivada negativa. Por derivación en q en el óptimo, F′(q)=pH₂′(v)=log₃((1−v)/v)=θ con p=log₃ 2. Los intervalos de abajo prueban θ<β en la franja y los signos opuestos en los extremos. Así existe exactamente una raíz allí.

Poner F=βq y definir

    s=1/(β−θ),     ρ=sθ−1/2=sβ−3/2,      δ=(1+λ)β−F.

Fijar una constante a>0 pequeña e Y=⌊a X^q h^s⌋. Hay al menos C₁ a^θ X^F h^ρ índices con regreso para X suficientemente grande. El número de mínimos ≤Y es a lo sumo

    C₂ (Y^β/(ln Y)^(3/2) + Y²/M)
    ≤ C₃ a^β X^F h^ρ + o(X^F h^ρ),

tomando 2ˡ entre Y y 2Y, con 2ˡ>Y. Se usó 2q−1−λ<F. Las constantes C₁ y C₃ pueden tomarse independientes de a fijo, pues ln Y/ln X→q y los factores de redondeo en la construcción son uniformes. Como β>θ, elegir a para que C₃a^β<C₁a^θ/4. Para X suficientemente grande se descarta menos de la mitad de la cota inferior.

## Equilibrar las esperas

Tomar W mínimo con 9(M+1)≤2·2^W y usar ⌊pW⌋ en la suma D. Por la [barrera de prefijos](LONGITUD_PREFIJOS.md),

    D = O(X^((1+λ)β) / h^(3/2)).

Elegir n=⌈C₄ X^δ/h^(3/2+ρ)⌉. El borde O(W²) es o(n) pues δ>0. La segunda pérdida es a lo sumo D/(n−3W²−W(W+1)), menor que un cuarto de la cuenta inferior inicial para C₄ suficientemente grande. Esto deja

    Ω(X^F h^ρ) mínimos con caída en O(X^δ / h^(3/2+ρ)) pasos.

Por ser mínimos de sus componentes bajo M, todos exigen rebasar X^(1+λ) para llegar a un menor. Las desigualdades de potencias anunciadas se siguen de los márgenes siguientes.

## Intervalos certificados

    python3 -B control_caida_marcas.py --cifras 22 --terminos 30

El [control racional](control_caida_marcas.py) reduce los logaritmos binarios a argumentos x entre uno y dos. Para z=(x−1)/(x+1) evalúa ln x como el doble de la suma de z^(2j+1)/(2j+1) para 0≤j<N, con resto entre cero y 2z^(2N+1)/((2N+1)(1−z²)). Las operaciones con intervalos se redondean hacia fuera. El test inferior usa el valor de G en una fecha interior. El superior usa G(t)+|G′(t)| como mayorante del máximo por concavidad en un intervalo de longitud menor que uno.

Los signos de G′ en 0,390259299 y 0,390259300 encierran el óptimo para toda la franja de q. Se obtiene

    0,360815399 < θ < 0,360815401,
    0,85394455  < F < 0,85394456,
    0,21000563  < δ < 0,21000564,
    0,11244     < ρ < 0,11245.

La [evidencia](evidencia_caida_marcas.txt) contiene los signos, los intervalos y los axiomas. En particular esta optimización deja δ estrictamente por encima de 0,21. No se concluye que ese plazo más corto sea imposible.

La [versión explícita](CAIDA_DOBLE.md) da los exponentes 0,8539 y 0,2101 para todo X≥2^4194304.
