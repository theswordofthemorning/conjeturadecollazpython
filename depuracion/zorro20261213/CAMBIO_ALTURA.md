# Ratón, Leonas, Cigarras y Vicuñas · Qué aporta una altura nueva

17 de diciembre de 2026 · C149, B140, A139 · [Inducción](INDUCCION_IMPARES.md) · [Salidas](SALIDA_INTERIOR.md) · [Control](CONTROL_CAMBIO_ALTURA.md) · [Axiomas](evidencia_cambio_altura.txt)

Se usa T en positivos, a/2 para a par y (3a+1)/2 para a impar, también después de 1. En la [red de huellas](RED_HUELLAS.md) entran xₖ=9k+2 e yₖ=81k+20 para 0≤k<L. Los códigos respectivos son 2k y 2k+1. S(a) reúne sus hojas terminales por bajadas y S(H,a) las de Tⁱ(a) para 0≤i≤H. Un lado une todos los pares de su conjunto. Conservamos los extremos antiguos y representamos cada lado añadido por esos pares. Esto preserva las conexiones entre extremos antiguos porque el lado sólo incide en sus hojas y nunca es terminal (admite R).

## Reiniciar en una visita

Con L=2^(h+1), h≥13 y H≥⌊6h/5⌋, sea a un lado antiguo. Para d≤H o para el primer regreso positivo d a 2 módulo 9, con z=Tᵈ(a), se cumple

    S(d+H,a) = S(H,a) ∪ S(H,z),     S(H,a) ∩ S(H,z) ≠ ∅.

En el primer caso se solapan los intervalos. En el segundo, [PasoInterior](PasoInterior.lean) coloca toda hoja anterior al regreso en S(a) o S(z) y da una hoja común aun cuando d>H. Esto no vale por simple concatenación para fechas arbitrarias mayores que H.

Tomar cualquier conjunto de esos reinicios por origen. Incorporar cada prefijo S(H,z) equivale a alargar el de a hasta d+H para cada par (a,d). En efecto, para pasar de a a una hoja añadida se atraviesa la hoja común. En sentido inverso las dos hojas incorporadas se unen pasando por a. Si hay varios d para un mismo a, basta el mayor cuando existe. [CambioAltura.exacta](CambioAltura.lean) demuestra ambas inclusiones con cierres simétricos y transitivos. [DestinoNuevo.real](DestinoNuevo.lean) comprueba que cada conexión representa una reunión de órbitas.

## Qué absorben todas las primeras salidas

Sea F la red original con S(H,z) para **cada primer destino exterior**, sin tope de índice. Es una red auxiliar finita. No se atribuye a todos esos destinos la admisión en la altura siguiente.

1. F contiene sobre los orígenes antiguos toda la red de plazo H+2. En efecto, el primer regreso t=2p+r+2 tarda al menos dos pasos. Si el destino es interior, su prefijo ya está disponible y el contacto es antiguo. Si es exterior se añade. En ambos casos se alcanza el prefijo de longitud t+H desde el mismo origen. Esto cubre en particular todo el incremento de reloj de h a h+1.
2. Si un lado arbitrario b tiene el mismo primer destino que algún lado antiguo a, todas las hojas de S(H,b) ya están conectadas entre sí en F. Con tiempos respectivos d y t, por el [reinicio exacto](ESCALA_TOTAL.md) se tiene S(H,b) ⊆ S(d+H,b) = S(t+H,a). Véanse [reloj y repetido](CambioAltura.lean).

**Condición necesaria para mejorar F.** Si dos lados antiguos desconectados en F se unen al admitir índices menores que M con el mismo H, existe un primer destino j que ningún lado antiguo tenía. El [representante máximo](RED_INTERIOR.md) de esa fibra en M tiene una hoja dentro y otra fuera de la componente en F del primer extremo.

Para probarlo, marcar las hojas de esa componente. Si todos los máximos fueran monocromáticos, también lo sería cada prefijo de la red ampliada por inclusión. El color de cada lado se leería en cualquiera de sus hojas iniciales. Cada enlace conservaría el color, contradicción. El punto 2 excluye los destinos antiguos en la fibra que cruza el corte. [DestinoNuevo.corte y nuevo](DestinoNuevo.lean) formalizan el argumento. El cruce no asegura por sí solo que la parte exterior contenga un elegido menor.

## Un solo lado o una cadena

Sean v y u dos lados admitidos desconectados. Se puede agregar una colección de lados cuyos prefijos tocan todos la componente de v por alguna hoja. Se obtiene conexión con u **si y sólo si** uno de esos lados toca también la componente antigua de u. En efecto, las únicas piezas antiguas alcanzables son la inicial y las que contienen alguna de las hojas añadidas. Esta unión se conserva al recorrer un enlace antiguo o un par nuevo. Véase [PuenteAltura.uno](PuenteAltura.lean). Se aplica en particular a las visitas propias de los lados de v, aunque v no visite esos valores personalmente.

En una ampliación arbitraria podemos contraer las componentes antiguas y dejar como puntos aislados las hojas que aún no aparecían. Cada lado nuevo une los puntos de su prefijo a coste uno. Una ruta mínima entre piezas distintas nunca necesita dos lados nuevos con el mismo primer destino. Sus prefijos son comparables por [inclusión](ESCALA_TOTAL.md) y el mayor conecta el punto de entrada del primero con el de salida del último. El mismo argumento permite conservar sólo un máximo por destino nuevo o antiguo, dando preferencia al lado antiguo en empate de conjuntos. Esto último es una prueba escrita sobre el coste, distinta de la equivalencia sin distancias.

## Una familia que salta la primera salida

Para todo entero q≥0 tomar

    k = 8261 + 2^36 q,     m = 23525 + 3^6 · 2^28 q.
    T⁸(yₖ) = yₘ,           T¹⁵(yₘ) = 3433859 + 28563737812992 q.

El código 2k+1 es elegido. Los pesos impares de los dos tramos son 6 y 10. Desde el último valor, la palabra de bajadas VDDDPDPPPR conduce a b=22635+54·3^20 q ≤ 3k. Se trata de diez bajadas, no de diez pasos de T. Como contraste, T³⁶(yₖ)=33953+81·3^20 q y R da el mismo b.

Para cualquier terminal s alcanzado por bajadas desde b, su índice distinguido j cumple 3j≤s≤b. Su código elegido es a lo sumo 2j≤2k. Por tanto para L>m y H≥15 hay descenso estricto de 2k+1 pasando por yₘ. [VisitaPosterior](VisitaPosterior.lean) verifica la familia, incluidas las bajadas y la elección del destino. La conclusión es una reducción a un menor. Su llegada a 1 usa la hipótesis de inducción.

En q=0, h=13, el primer destino de y₈₂₆₁ es x₈₃₆₄₅ en la fecha 3. Sigue fuera al duplicar L=16384, pero y₂₃₅₂₅ entra. El camino de códigos 16523 → 47051 → 6366 usa las hojas 1270363 y 19099. La salida 55013 del ejemplo anterior nace en otro lado de la componente. Su vuelta al valor de 16523 no da un ciclo de éste.

**Alcance neto.** Para q>0 la altura propia h=⌊log₂ k⌋ es al menos 36. Ya H≥43 contiene la fecha 36 y el camino por R a b. Se obtiene entonces el elegido menor en la red original sin el lado auxiliar. La progresión extiende la identidad a infinitos miembros, pero entre ellos sólo q=0 gana el descenso a su plazo inicial al ampliar la altura. No se deduce cobertura uniforme de los otros pendientes, ni se excluye el [ciclo sin salida](SALIDA_INTERIOR.md).
