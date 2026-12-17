# Ratón, Leonas, Cigarras y Vicuñas · Una secuencia común sin saltos

16 de diciembre de 2026 · C110, B101 y A100 · [Orden](ORDEN_HUELLAS.md) · [Lean](SinSaltosHuellas.lean) · [Potencial](RitmoHuellas.lean) · [Evidencia](evidencia_prolongaciones.txt)

## Las etapas se repiten enteras

Para T positivo, par a x/2 e impar a (3x+1)/2 sin detenerse, fijar una componente inicial a plazo H y sus huellas F(x,i), que incluyen todos los terminales iniciales de la componente. Si F(x,i)⊆F(y,j), existe k≤j con F(x,i)=F(y,k).

Para comprobarlo, si hay igualdad tomar j. En otro caso, sea k+1 la primera salida de y fuera de A=F(x,i). Entonces C=F(y,k)⊆A. Si x hubiera salido de C antes de completar A o en su última fecha, su primera salida y la de y desde C tendrían la misma fuente, por el argumento de [frontera común](ORDEN_HUELLAS.md#una-frontera-común). Así la nueva rama de y estaría contenida en A, contradicción. Por tanto C=A. [sinSaltos](SinSaltosHuellas.lean) lo certifica.

Suprimidas las repeticiones, las listas de etapas de los diferentes lados son prefijos de una sola secuencia. Esto determina el orden de incorporación de los terminales. Las fechas de incorporación pueden ser diferentes.

## Cuántas etapas caben en d fechas

Entre H y H+d se observan, sumando todos los lados de una componente y quitando conjuntos repetidos, **a lo sumo ⌊(d+4)/3⌋ huellas distintas estrictamente mayores que la inicial**. Se consideran plazos individuales hasta H+d. Basta tomar un lado cuya huella final sea máxima. Todas las etapas de los demás se dan en él por el resultado anterior.

Marcar a si a≡11 módulo 16, a≡23 módulo 32 o a≡51,115,147,243 módulo 256. Un aumento de la huella al pasar de a a T(a) obliga a que a esté marcado. En efecto, [necesaria](FechasTerminales.lean) deja las dos primeras clases o a=16k+3 con novedad en 6k+1. Aplicar allí la condición de ocho clases deja los cuatro restos indicados.

Sea I(a) el indicador de marca. Para construir un potencial V entre 0 y 4 en los residuos módulo 256 empezar con ceros y reemplazar simultáneamente

    V(r) ← max(0, 3I(r)−1 + max{V(u), V(u+128)}),   u=T(r) mod 128.

La undécima aplicación deja intacta la tabla. [El programa](control_ritmo.py) reconstruye las cifras. [RitmoHuellas](RitmoHuellas.lean) comprueba en el núcleo las 512 entradas de la desigualdad y la levanta a todos los naturales,

    3I(a) + V(T(a) mod 256) ≤ 1 + V(a mod 256).

Al sumar d pasos se obtiene 3ΣI≤d+4. Lean verifica la condición necesaria para el cambio y esta suma. El paso de la suma a la cantidad de etapas de toda la componente usa la prueba escrita del primer apartado.

En cinco fechas el máximo es tres. En las [nueve alturas](CONTROL_PROLONGACIONES.md) se alcanza en 360 componentes iniciales. La cota para d=5 es ajustada. Queda abierto si para plazos largos puede sostenerse una frecuencia de un tercio de novedades efectivas.
