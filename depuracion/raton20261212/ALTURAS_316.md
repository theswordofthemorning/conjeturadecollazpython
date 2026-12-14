# Dos reducciones de la altura en −316

[Origen de la pregunta](SALIDA_472.md) · [Traslados y terminación](ReducirAltura.lean) · [Seis menores](SeisMenores.lean) · [Criterio reducido](BaseAlturas.lean) · [Control](control_veinte.py) · [Evidencia](evidencia_control_veinte.txt)

## La cantidad que baja

T(n)=n/2 en pares y (3n+1)/2 en impares positivos. Se escribe u∼v si Tⁱ(u)=Tʲ(v) para dos enteros i,j≥0. Cada reloj empieza en cero. Para R(x)=9x+2, escribimos J(x) para x∼R(x). Un acierto en x admite cualquier salto del 1 al 7. En esta nota todos los orígenes satisfacen x≡11 módulo 15.

Sea A=ν₂(x+316). **Desde A=75 la pregunta J(x) se reduce a una pregunta de la misma fase con altura A−22 y dos preguntas de la fase −16.** En −16 se puede reducir la altura de dos en dos. Así se llega a una franja finita de alturas en ambas fases. Cada franja contiene infinitos enteros.

## Dos preguntas menores

Para A≥50, W=x+316, poner

    y=3W/128−16,    z=W/2−145.

Se tiene 0<y<z<x, ambos de la familia 11. Los tres enlaces son

    T^50(x)    = T^43(y),
    T^43(R(y)) = T^49(z),
    T^49(R(z)) = T^50(R(x)).

Si J(y) vale, J(x) equivale a J(z). En particular J(y) y J(z) bastan. No se exige que z vuelva a la fase de partida. [Alturas.dos y menores](ReducirAltura.lean).

También hay seis menores para el tercer salto desde A=78. Escribir W=2^78 t, eᵢ=71−4i e yᵢ=3·2^eᵢ t−16 para 0≤i<6. Sea cᵢ=3^(68−4i)t−1. Las dos salidas a tiempo eᵢ de yᵢ y R(yᵢ) son cᵢ y cᵢ₊₁. Las salidas a tiempo 78 de x y R³(x) son c₀ y c₆. Por tanto las seis J(yᵢ) implican x∼R³(x). [Alturas.seis](SeisMenores.lean).

## Una regla que sí se repite

Si A≥61, poner

    u=27W/2^9−16,    v=27W/2^13−16,    y=3^14 W/2^22−316.

Los tres están en la familia 11. Con t=W/2^61 las identidades verificadas son

| Rama | Otra rama | Sitio |
|---|---|---|
| T^61(x) | T^52(u) | 3^51 t−1 |
| T^52(R(u)) | T^48(v) | 3^47 t−1 |
| T^48(R(v)) | T^39(y) | 3^43 t−1 |
| T^61(R(x)) | T^39(R(y)) | 3^36 t−17 |

El ciclo de −17 tiene once pasos y siete salidas impares. Dos vueltas explican 22 y 14. En la otra rama −1 tiene una salida impar por paso, dejando una diferencia de ocho en el exponente. Dos preguntas en −16 cubren cuatro cada una. Si J(u) y J(v) valen, J(x) equivale a J(y).

En −16, si B=ν₂(u+16)≥17, definir u′=9(u+16)/4−16. Las ramas de u y R(u) al paso 17 dan las mismas salidas que u′ y R(u′) al paso 15. Así J(u) equivale a J(u′). La altura cae de B a B−2.

**Cómo termina.** Para evitar volver a las [clases ya retiradas](RETIRO_SIETE.md), la demostración conjunta aplica la primera regla desde A=75 y la segunda desde B=55. La primera se repite ⌊(A−53)/22⌋ veces hasta llegar a 53,…,74. La segunda se repite ⌊(B−53)/2⌋ veces desde B≥55, hasta 53 o 54. Las fórmulas de los recuentos se siguen de las restas exactas y los umbrales. [Lean](ReducirAltura.lean) certifica la terminación y suficiencia mediante inducción en una cota de la valoración. El tamaño crece en los dos pasos que se repiten.

## Recuperación con siete opciones

[Alturas.equivalencia](BaseAlturas.lean) permite retirar también 2^55∣x+16 y 2^75∣x+316 del criterio de la [salida de −472](SALIDA_472.md). En las dos franjas terminales basta recuperar J para los y con y%27≠2, pues las salidas de cada reducción cumplen esa condición. Los auxiliares u,v de la vuelta de 22 tienen altura al menos 62 cuando A≥75.

En la franja terminal los candidatos Rⁱ(y), 0≤i<2^48, evitan las clases retiradas. Los [índices modulares](evidencia_control_veinte.txt) descartan la entrada en otras fases por el [orden de 9](PosicionesOnce.lean). Para volver a la propia fase, la congruencia de posición módulo 2^51 obliga a i=0. Ahí y tiene altura inferior al umbral de retirada. Todos son pares y los posteriores tienen resto 20 módulo 27. [Retiro.par](RetiroSiete.lean) recupera J a partir de los aciertos.

La reducción aporta un número finito de preguntas terminales por entrada. Faltan sus encuentros. Las constantes de la tabla miden enlaces entre ramas, sin imponer plazos a J. El [nuevo criterio en P](FAMILIA_VEINTE.md) trata la misma obstrucción desde otra familia.
