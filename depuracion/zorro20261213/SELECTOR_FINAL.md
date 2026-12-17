# Ratón, Leonas, Cigarras y Vicuñas · El extremo de todas las hojas acumuladas

16 de diciembre de 2026 · C126, B117 y A116 · [SelectorFinal](SelectorFinal.lean) · [ExtremoMonotono](ExtremoMonotono.lean) · [EntreExtremos](EntreExtremos.lean) · [Evidencia](evidencia_extremos.txt)

## Un extremo al que llegan todas las hojas

Usar T positivo continuado después de 1. Escribir U(a) para el terminal elegido por bajadas con la prioridad **P, D, V, R**, deteniéndose cuando no queda ninguna. Si H≥0, todo terminal t de la huella acumulada S(H,x) satisface

    t ⇝ U(Tᴴ(x)).

La relación admite un prefijo ordinario de T seguido de bajadas. La conclusión vale sin suponer terminación ni excluir ciclos. U(Tᴴ(x)) pertenece a la propia huella.

## Dos monotonías

Primero, U(a) ⇝ U(T(a)). Se prueba por inducción fuerte en a. En un par y en un impar 1 módulo 4 los extremos son iguales. Si a≡3 módulo 4 sin V, sólo queda R cuando esté permitida. Al bajar por R se conserva el fin de la racha impar. La ruta inversa desde U(a) a a consiste sólo en pasos de T. Se puede proseguir hasta T(a) y bajar.

Si se permite V, escribir a=2b+1 con b impar. Se tiene U(a)=U(b) y T(a)=2T(b)+1. Si T(b) es impar, se aplica la inducción en b. Si es par, tiene resto 2 módulo 4 y U(T(a))=U(T³(b)). La inducción se aplica sucesivamente a b, T(b) y T²(b), todos menores que a.

Segundo, para cualquier bajada de a a b se tiene U(b) ⇝ U(a). P y D dan igualdad. R usa la primera monotonía porque T(b)=a. En V, si b es impar hay igualdad y si b es par tiene resto 2 módulo 4. Se tiene entonces U(2b+1)=U(T²(b)), lo que basta por dos usos de la primera monotonía. Se remonta la ruta de bajadas desde t hasta su fecha de origen y se avanza hasta H. [ExtremoMonotono](ExtremoMonotono.lean) formaliza ambas operaciones.

## Dos extremos y una precaución

Sea E(x) el terminal de [prioridad R](PRIORIDAD_R.md). Aquí E sólo denota esa elección, no la cuenta de pares de otros resultados. Para cualquier terminal t, x ⇝ t equivale a E(x) ⇝ t, por el orden de las visitas a 20 módulo 27 y la llegada compartida en el caso t=1.

Si la órbita de x no acaba en un ciclo distinto del de 1, se tiene exactamente

    t ∈ S(H,x)  ↔  t es terminal, E(x) ⇝ t y t ⇝ U(Tᴴ(x)).

La suficiencia usa el [criterio del hueco](INTERVALO_VISITAS.md). Incluye la posibilidad de divergencia. Para usar el intervalo en una prueba de exclusión de ciclos hay que mantener explícita la alternativa cíclica o recuperar fechas que impidan dar una vuelta. Los dos extremos se calculan por descenso, aunque comprobar una accesibilidad sin horizonte puede exigir trabajo adicional.
