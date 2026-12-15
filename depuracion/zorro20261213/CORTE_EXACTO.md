# Ratón y Leonas · La copa y el primer corte directo

15 de diciembre de 2026 · [Tres preguntas](TANDAS.md) · [La rama impar](RAMA_IMPAR.md) · [Vecino obligado](RIGIDEZ_SALIDA.md) · [Datos](evidencia_espera29.txt)

**Dentro de cada una de las 6800 clases hay una progresión infinita entera que se resuelve con dos visitantes menores. En esa misma progresión ningún árbol binario finito de visitas directas afines basta.** Se puede fijar la longitud inicial de la racha. La espera restante hasta la primera fórmula directa tiene media tres y carece de máximo. [Lean](CorteExacto.lean) comprueba el primer corte exacto desde s=109. La [clasificación posterior por peso](UMBRAL_35.md) lo extiende hasta el umbral exacto de cada padre.

Aquí «resolver» significa demostrar que cada origen se reúne con un menor. La llegada a 1 depende todavía de los destinos. El plazo mide la posibilidad de dar una fórmula afín para una clase. Una trayectoria individual puede tener otro encuentro anterior.

## Familia y resultado

T divide el par por dos y lleva el impar x a (3x+1)/2. Ambos relojes parten de cero y siguen tras el 1. Para n≥5 escribir

    X=T¹⁶(n)+1=2ˢq,  q impar,  s≥9,  d=s−9.
    U=3ᵈq=288248217+2²⁹t,   t≥0.

Esta última condición define la familia. Fijados r=n mod 589824 y s, selecciona exactamente una progresión de paso 589824·2^(s+29). En efecto, para n=r+589824b el valor de X aumenta en 3ᵖ por unidad de b, con p=peso₁₆(r)+2. Basta resolver

    3ᵈ(T¹⁶(r)+1+3ᵖb) ≡ 2ˢ·288248217    (mod 2^(s+29)).

El coeficiente de b es impar y el segundo miembro fija la valoración exacta. Al avanzar un término de la progresión, t aumenta en 3^(p+d). En adelante poner

    h₀=16+s+29,    A=2567997+3¹⁴t,    a=v₂(A).

| Pregunta para el mismo n | Resultado |
|---|---|
| ¿Cuándo se reconoce una terna suficiente? | En h₀ para toda s≥9. Se permite que el encuentro efectivo sea posterior. |
| ¿Cuál es el primer corte h que admite un menor afín directo? | Exactamente h₀+a+2 si s≥109 y r está entre los 6800 restos. |
| ¿Qué gana una familia completa? | La terna cubre todos sus miembros con la condición inicial. A cada plazo fijo quedan subprogresiones sin la fórmula directa. |

**Alcance de F.** En el corte h se pide m=b+Bt′, positivo y menor que n+9·2ʰt′ para todo t′≥0, y un reloj propio fijo j con Tʲ(m)=Tʰ(n+9·2ʰt′). Pueden cambiar b, B y j de una clase a otra. El predicado `Directa` permite incluso b=0 para la exclusión. La construcción que alcanza el mínimo da b positivo. Una fórmula válida desde un representante anterior vale también al desplazar el parámetro. Cualquier fórmula directa persiste al abrir cifras posteriores, prolongando ambos relojes por igual.

## Cómo se reúnen las ramas

Para k=8 y 9 se busca un menor que llegue a X/2ᵏ−1. Si hay un par en los 16 pasos iniciales, el menor es el propio valor y su reloj j empieza en cero. Si todos fueron impares, el menor es (n+1)/2ᵏ−1 y j=16. La [cota de tamaño](SALIDA_OCHO.md#dos-condiciones-que-funcionan-en-todas-las-clases) y [ListoAfin.lean](ListoAfin.lean) justifican el orden y la pendiente.

Tras s−k entradas impares más en el visitante y s en el centro, las tres cantidades aumentadas en uno son 3U, 3⁹U y U. Los 29 pasos siguientes producen esta tabla. Los pesos físicos pertenecen sólo a esos 29 pasos.

| Rama | Entrada aumentada | Peso | Salida aumentada |
|---|---:|---:|---:|
| Izquierda, k=8 | 3U | 13 | 2567997+3¹⁴t = A |
| Centro | 3⁹U | 6 | 7703991+3¹⁵t = 3A |
| Derecha, k=9 | U | 16 | 23111973+3¹⁶t = 9A |

Verificar el valor y el peso en t=0 basta por elevación. Si A=2ᵃz con z impar, tras a pasos comunes permanecen las cantidades aumentadas w, 3w y 9w con w=3ᵃz. En dos pasos el centro se reúne con la izquierda si w≡3 mod 4 y con la derecha si w≡1 mod 4. El encuentro usa h₀+a+2 pasos desde n y j+s−k+29+a+2 desde el menor elegido. [SalidaVeintinueve.lean](SalidaVeintinueve.lean) da la reducción a un menor en el mapa clásico. [VecinosListos](VecinosListos.lean) y [CorteExacto](CorteExacto.lean) conservan además las pendientes de la familia.

**Ejemplo de la terna.** En la clase 516607, n=7645085098495 tiene s=9, t=225 y a=1. El centro alcanza 3640734074 en 57 pasos y el menor 121084203416 lo alcanza en 32. El ejemplo ilustra la parte constructiva. El argumento de rigidez de esta ficha usa s≥109 para excluir las fórmulas anteriores.

## Por qué ningún otro visitante directo se adelanta

Para s≥109 considerar h=29+L pasos tras la primera racha, con 0≤L≤a. En el centro hay seis impares hasta 29 y después L impares más. Por eso **h−pesoₕ=23** con independencia de L. La condición del [vecino obligado](RIGIDEZ_SALIDA.md#el-punto-obligado) es s≥4·23+17=109.

Poner x=3ˢq−1 y llamar y al sitio del visitante antes de sus últimos h pasos. La rigidez fuerza 3ⁱ(y+1)=3⁶(x+1), con i=k+6≥0. El centro tiene x+1≡474728107 módulo 2²⁹. Este dato fija y+1 módulo 2²⁹ para cada i. Para una entrada j definir

    D(j)=2²⁹(T²⁹(j)+1)−3^peso₂₉(j)·(j+1).

Se tiene D(x)=1815560973. Sea v=peso₂₉(y). Para que los coeficientes se igualen tras L impares del centro, el visitante debe leer exactamente e=v−i pares durante esos L pasos. Si e<0 es imposible, lo que excluye i≥30.

Escribir Y=T²⁹(y) y Z=T²⁹(x). Si el visitante termina en el mismo punto, entonces

    Y+1 ≤ 3ᵉ(Z+1) ≤ Y+2ᵉ,
    2²⁹·[3ᵉ(Z+1)−(Y+1)] = 3ᵉD(x)−D(y).

La primera igualdad de la cota inferior obliga a e=0. Cada paso par añade una unidad al numerador en la coordenada aumentada. La suma mayor se obtiene poniendo antes los e pares. [RigidezDemora.lean](RigidezDemora.lean) prueba las cotas por inducción.

Las [treinta firmas](firmas_espera29_20261215.jsonl) descartan quince índices por peso, once por distancia y dos por igualdad en la cota inferior con e>0. Sólo quedan i=5 e i=6. El primero exige la visita al derecho 3x+2 de la rama inicial. El segundo exige que el visitante sea el propio origen. [RamaFinal.lean](RamaFinal.lean) elimina ambas posibilidades para un menor. [RigidezTabla](RigidezTabla.lean) y [RigidezFinal](RigidezFinal.lean) verifican la unión de los pasos.

En L=a se ha llegado al par del centro. Al leerlo, el nuevo sitio es 1 módulo 3 y sólo admite una última entrada par. El reloj cero viola la pendiente disponible. Retroceder esa mitad llevaría a la visita que acabamos de excluir. [MinimoDirecto.lean](MinimoDirecto.lean) prueba así la exclusión hasta h₀+a+1 inclusive. La construcción alcanza el paso siguiente. Por persistencia se descartan también los cortes anteriores a h₀.

## Distribución de la espera

Fijar un solo padre pendiente y una sola longitud s≥109. El parámetro t avanza con paso impar, al igual que A. Por densidad natural relativa en esta progresión se tiene

    Pr(a=j)=2^(−j−1) para j≥0.
    Pr(F todavía ausente en h₀+L)=2^(1−L) para L≥1.

En L=0 faltan todos. La espera media es 2+1=3. Cada a exacto aparece en una progresión infinita, y ambos lados del encuentro aparecen por igual. Para cualquier árbol binario finito, basta tomar el mayor corte de sus hojas y escoger a que lo supere. Sigue habiendo infinitos orígenes a los que F no llega a tiempo. A cada origen le corresponde un a finito porque A es positivo. Esta familia permite distinguir el tamaño del árbol de la validez de una regla de coalescencia.

En [los dos controles de 512 clases](clases_espera29_20261215.jsonl) el número sin F a plazos 0 a 10 es 512, 512, 256, 128, 64, 32, 16, 8, 4, 2 y 1. Se eligieron los padres 27 y 65535, con distintas fórmulas de visitante. Los [224 ejemplos](ejemplos_espera29_20261215.jsonl) incluyen los bordes s=9,108,109,150 y a hasta 128. Cada fila guarda n, s, t, a, reloj del centro, sitio común, k, menor, reloj del menor y pendiente. Los tiempos en s<109 son los del encuentro construido.

## Reproducción

La búsqueda exploratoria partió de las distancias 8 y 9 sugeridas por [la disponibilidad de vecinos](SALIDA_OCHO.md#cómo-se-eligieron-los-vecinos). Abre las paridades con una sola cifra compartida por los tres orígenes. Guarda un representante por relaciones entre los tres sitios. La prueba emplea el testigo resultante y no requiere que 29 sea el menor plazo entre otras construcciones.

Lean 4.32.2 verifica `espera29` para todo umbral de origen y `exacto29` para cada miembro. Las dependencias impresas están contenidas en propext, Classical.choice y Quot.sound. Las densidades y la progresión exacta por clase son deducciones escritas. [El control](control_espera29.py) y [la segunda lectura por cifras](verificar_espera29.py) coinciden en los 6800 primeros representantes tanto en s=9 como en s=109. Los [datos](evidencia_espera29.txt) sirven para contrastar las fórmulas.

Tras [preparar RamaFinal](RAMA_IMPAR.md#reproducción) y [SalidaProgresion](SALIDA_OCHO.md#evidencia-y-límites), desde la misma carpeta ejecutar lo siguiente.

```bash
for i in RigidezSalida RigidezCoste RigidezVecino RigidezAncla SalidaVeintinueve RigidezTabla RigidezDemora RigidezFinal EsperaVeintinueve MinimoDirecto ListoAfin VecinosListos CorteExacto
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean"
done
python3 -B buscar_terna29.py --izquierda 8 --derecha 9 --plazo 29
python3 -B control_espera29.py --salida "$LEAN_PATH"
python3 -B verificar_espera29.py --directorio "$LEAN_PATH" --pendientes "$LEAN_PATH/pendientes.txt" --base ../../afirmaciones.db
```
