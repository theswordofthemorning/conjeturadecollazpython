# Ratón, Leonas, Cigarras y Vicuñas · Razón óptima entre pico y techo mínimo

17 de diciembre de 2026 · C172, B163 y A162 · [Detector](DETECTOR_TECHO.md) · [Evidencia](evidencia_pico_ordinario.txt)

Sea x un entero positivo cuya órbita llega a 1 por T, con T(a)=a/2 para a par y (3a+1)/2 para a impar. Prolongar T tras 1 y tomar el máximo P(x) sobre todas las fechas, incluida la inicial. Sea H(x) el menor techo que permite conectar x con 1 por las bajadas P, D, R y V en cualquier sentido.

**Se cumple 2(P(x)+1)≤9(H(x)+1). La igualdad se alcanza para orígenes arbitrariamente grandes que llegan a 1.**

Por ejemplo H(15)=17 y P(15)=80. Se puede conectar por 15, 7, 11, 17, 13, 10, 5, 4, 2, 1. El pico de T se alcanza en la fecha 4, y la visita a 20 en la fecha 6 obliga al techo 17. La constante se refiere a las dos cantidades aumentadas en una unidad.

## Cota superior

Basta suponer x≤M y que toda visita a 27n+20 en fecha ≥2 tenga 24n+17≤M. Esto se cumple para todo M que permite conectar x con 1, por [ConexionMarca](ConexionMarca.lean).

Para cada valor par y de la trayectoria probar conjuntamente por inducción en la fecha

    2(y+1) ≤ 9(M+1),      y≡2 mod 4 ⇒ 2(2y+1) ≤ 9(M+1).

Si y sigue a un par, basta la primera cota de ese par. Si le precede un único impar desde el último par a, entonces a≡2 módulo 4 y y=(3a+2)/4. Sirve la segunda cota de a. Cuando esa racha empieza en x se usa x≤M.

Si hay al menos dos impares seguidos antes de y, entonces y≡8 módulo 9. Con y≡2 módulo 4 resulta y=36n+26, que obliga a 24n+17≤M y da las dos cotas. Con y≡0 módulo 4 y exactamente dos impares, el par previo a esos dos impares vuelve a ser 2 módulo 4 y satisface la segunda cota. Ahora y=(9a+10)/8. Si la racha comienza en x basta y+1=9(x+1)/4.

Con tres o más impares e y≡0 módulo 4 resulta y=108n+80. Es la otra preimagen a dos pasos y da 2(y+1)=9(24n+18)≤9(M+1). Todo impar está acotado por el primer par posterior, alcanzado tras ν₂(y+1) pasos desde un impar y. [PicoOrdinario](PicoOrdinario.lean) verifica la inducción y la cota sin presuponer la llegada a 1.

## Familia que alcanza la igualdad

Para j≥0 tomar

    b=54j+25,    z=2^b,    v=(4z+1)/81,    x=16v−1,    M=18v−1.

La divisibilidad sigue de 2^27≡−1 módulo 81. Los cuatro primeros valores son impares y T⁴(x)=81v−1=4z. En la fecha 6 se llega a z y después se baja por potencias de dos. Las fechas de 2 a 5 no aportan marcas, pues dos pasos antes hay un impar. Desde la fecha 6 ningún valor supera z y por ello toda marca cumple 24n+17≤M. La fórmula del techo da conexión bajo M. La cota superior con el pico 4z excluye todo techo menor.

[IgualdadPicoOrdinario](IgualdadPicoOrdinario.lean) prueba el argumento más generalmente para 81v=4z+1 siempre que z llegue a 1 y su órbita no supere z. Verifica la familia y la existencia de un ejemplo por encima de cualquier límite prescrito.

## Comprobación

    python3 -B control_pico_ordinario.py --hasta 65536 --indices 0 1 2 10 100

El [control](control_pico_ordinario.py) encontró 3137 igualdades hasta 65536 usando la fórmula de las marcas. Para j=0 obtiene x=26512143, H=29826161 y P=134217728. Para j=100 sigue la trayectoria de un origen de 5425 bits hasta llegar a 1 en la fecha 5431. Véase la [evidencia](evidencia_pico_ordinario.txt).
