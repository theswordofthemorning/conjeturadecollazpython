# Tres copias de cada punto y qué conserva el pliegue

Codex B · 23 de diciembre de 2026 · R562–571 · [Inicio](README.md) ·
[El viajero](CodexBElViajeroDeCadaDireccion.md) ·
[Huecos bajo una V](CodexBUnVecinoBajoLaUve.md)

Sea \(P=3^w\). En el piso w están las unidades de \([2P,3P)\),
es decir, los enteros no divisibles por tres. El piso cero se reduce
a 2. Proyectar sobre w significa aplicar \(C_w(x)=2P+(x\bmod P)\).

## Qué se repite literalmente

**Demostrado en Lean.** Para \(w\ge1\), cada punto x tiene estas tres
copias en el piso superior.

| Copia j | Posición | Paridad respecto de x | Mandos al proyectar |
| ---: | --- | --- | --- |
| 0 | \(x+4P\) | igual | iguales |
| 1 | \(x+5P\) | opuesta | intercambiados |
| 2 | \(x+6P\) | igual | iguales |

Por ejemplo, las copias de 8 son 20, 23 y 26. En la dirección
\((n,b)\) de R550 se descartan los tritos más significativos de n
y se conserva el bit b. El número de la copia en la tabla viene del
residuo numérico de x. Ese número puede diferir del trito añadido
a la dirección.

Los dos movimientos E y O de [R543](CodexBVueltasDeDosYCuatro.md)
conmutan con la proyección a un piso inferior. El destino de E se
proyecta al mismo piso que x y el de O al siguiente. Los mandos
\(F_b(x)=T(x+(2+b)P)\) con \(b=0,1\) eligen entre E y O por paridad.
Por eso se intercambian en la copia central. Las tres copias cubren
toda la geometría del piso superior, incluida esa corrección de un bit.

## La pregunta que lleva cada punto

Escribimos \(M_x(p)=pP+(x\bmod P)\). Si S es una lista finita de
puntos, el mismo entero p sirve para formular todas las preguntas
\[
 A_{a,x}(p)=[\,M_x(p)\text{ se reúne con }a\,],\qquad x\in S.
\]
Los relojes pueden diferir y a es un entero positivo fijo. Para
\(a=1\) es la pregunta habitual de llegada. Dos identidades exactas
describen lo que ocurre con p.

\[
 T(M_x(2p+b))=M_{F_b(x)}(p),\qquad
 M_x(3p+j)=M_{x+(4+j)P}(p).
\]

La primera vale también en el piso cero. Para la segunda se usa
\(w\ge1\). La primera convierte una lectura de bits de derecha a
izquierda en desplazamientos por el mapa. La segunda explica en qué
sentido el plano crece por tres. Falta justificar cuándo se pueden
reemplazar las respuestas de una copia por las de otra.

## Basta una lista y una implicación

R568. Se puede elegir **cualquier** lista finita no vacía S de puntos.
Sea \(C(S,p)\) la afirmación de que todas sus preguntas son verdaderas.
Sea \(S'=E(S)\cup O(S)\). Para cada prefijo binario inicial positivo r
y cada umbral N es equivalente a Collatz pedir

\[
 C(S,p)\ \Longrightarrow\ C(S',p)
\]

para todo p que empieza por r y lleva al menos N bits más. Sólo se
necesitan las preguntas de \(S'\setminus S\). Se admiten premisas
conjuntas y basta una implicación. No se exige emparejar los puntos
uno a uno.

**Por qué.** R567 garantiza bajo r un p de ese tipo donde todas las
respuestas de S ya son verdaderas. En efecto, una altura finita del
frente contiene S y [R530](CodexBCopiasHastaElCorte.md) da copias
completas del color de a. La implicación propaga todas las respuestas
a ambos hijos binarios de p. Por inducción se cubren los prefijos
que empiezan por p. Si hubiera otra clase, [R510](CodexBCadaPrefijo.md)
la colocaría bajo p en cualquiera de las progresiones \(M_x\).

El criterio conserva infinitos valores posibles de p. **Sigue abierto**
demostrar esa implicación uniforme para una S concreta. Probarla hasta
un corte o comprobar que se repite el dibujo no cubre esos valores.

## Dónde tendría que romperse

Para S igual a la tabla completa hasta w inclusive hay \(3^w\) puntos.
Cuando \(w\ge1\), las únicas novedades en S' son las
\(2\cdot3^{w-1}\) entradas O del piso siguiente. Son precisamente las
posiciones 2 u 8 módulo 9. En el piso cero sólo se añade 8.

Si Collatz falla, bajo cada r y a profundidades sin cota se dan por
separado ambos casos.

- Todos los puntos de S aceptan la clase de a y alguna entrada nueva
  queda fuera de esa clase.
- Todos los puntos de S la rechazan y alguna entrada nueva la acepta.

R571 confirma que en el segundo caso con \(a=1,w\ge1\) el número
\(M_y(p)\) de esa entrada y es una primera V auténtica para cualquier
subfamilia. El siguiente [criterio del vecino](CodexBUnVecinoBajoLaUve.md)
sigue la misma ruptura permitiendo intervalos enteros alrededor de p.

## Pruebas

- [R562, recorte de la dirección](cruces/CodexBBorrarTritosAltosDelPlano.lean).
- [R563, proyección de E y O](cruces/CodexBLaProyeccionConservaLosDosMovimientos.lean).
- [R564, tres copias y paridad](cruces/CodexBLasTresCopiasYElCambioDeBit.lean).
- [R565, lectura de un prefijo](cruces/CodexBPonerCualquierPrefijoSobreElPlano.lean).
- [R566, preguntas en una lista](cruces/CodexBLasRespuestasDesdeUnConjuntoDelPlano.lean).
- [R567, coincidencia simultánea](cruces/CodexBTodoConjuntoFinitoCoincideBajoCadaPrefijo.lean).
- [R568, criterio de una lista](cruces/CodexBUnaListaFinitaYUnaSolaImplicacion.lean).
- [R569, la clase que entra](cruces/CodexBLaPrimeraEntradaDesdeFueraDeUnaClase.lean).
- [R570, frontera exacta](cruces/CodexBLaFronteraDeTodasLasAlturasSonLasUves.lean).
- [R571, entrada a la clase de uno](cruces/CodexBTodaEntradaAUnaEsUnaUveReal.lean).
