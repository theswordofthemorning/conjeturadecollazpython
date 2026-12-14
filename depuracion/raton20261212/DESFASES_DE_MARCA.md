# Reuniones con relojes distintos

[Finitud de clases](CLASES_DE_MARCA.md) · [Primeras fechas](FECHAS_DE_MARCA.md) · [Diferencia fija en Lean](DesfaseMarca.lean) · [Separación en Lean](DesfasesAislados.lean)

Usamos T(x)=x/2 en pares y (3x+1)/2 en impares, sin detenerlo en 1. Para b≥1 escribimos U(b)=(9^b−1)/8, x_b(t)=T^t U(b) y q_b(t)=2b+sₜ(U(b)), donde s cuenta las entradas impares anteriores al extremo. Los dos relojes empiezan en sus respectivas U.

## Una clase por diferencia de tiempos

Fije i≥1 y z entero. Se buscan b≥1 con x_i(t)=x_b(u) y u−t=z. En cada recorrido exigimos que las entradas anteriores al extremo sean distintas y mayores que 1. El extremo puede repetir o valer 1.

**Todos los b admisibles pertenecen a una sola clase de marca, si hay alguno.** Por tanto son finitos. Para |z|≤H hay a lo sumo 2H+1 clases y sólo un número finito de índices, con H entero no negativo. A lo sumo uno por cada z puede ser principal. No se requiere fijar el lugar físico de reunión. El desfase absoluto cuatro es imposible.

Para un prefijo considerado, la cota [de Pandas](../revision20261209/PANDAS_ENTRADAS.md#cobertura-y-resultado-global) da

    1 ≤ ρ_b(u) = 2^u x_b(u) / (3^sᵤ(U(b)) U(b)) < 3/2.
    8/9 ≤ R_b(u) = (1−9^(−b))ρ_b(u) = 8·2^u x_b(u) / 3^q_b(u) < 3/2.

En una cita con k=q_b(u)−q_i(t) se obtiene

    16/27 < R_b(u)/R_i(t) = 2^z / 3^k < 27/16.

Sólo cabe un entero k, pues (27/16)²<3. Con z=4, los k≤2 dan al menos 16/9 y los k≥3 dan a lo sumo 16/27. Con z=−4 se invierten los papeles.

Si otro c se reúne con i a tiempos w,v de diferencia v−w=z, avance la primera cita w pasos y la segunda t pasos. Las U de b y c quedan en la fecha común u+w=v+t. Los sitios coinciden con x_i(t+w) y los dos pesos son q_i(t+w)+k. La igualdad de marcas se ha obtenido aunque los tiempos añadidos ya salgan de los prefijos simples. [desfase_unico y sin_cuatro](DesfaseMarca.lean) usan aritmética entera bajo la hipótesis explícita ρ<3/2. [fin_acotado](Representantes.lean) concluye la finitud a partir de esa misma hipótesis.

No se pueden quitar sin más las condiciones de los prefijos. Por ejemplo, un centro que llega puede dar vueltas entre 1 y 2 y así cambiar la diferencia en múltiplos de dos. Para órbitas inyectivas las condiciones se cumplen automáticamente.

## Las fechas se aíslan en cualquier órbita inyectiva

Sea x un positivo cuya trayectoria es inyectiva. Para cada entero h≥0 preguntamos si existe un b≥1 y un t≥0 tales que

    T^(h+t) x = T^t U(b).                                          (1)

Es decir, la U empieza cuando x ya lleva h pasos. Llamemos S(x) al conjunto de h para los que esto es posible. No se exige que U(b) esté sobre la trayectoria de x.

**Para todo entero D≥0 existe N tal que, si h,k pertenecen a S(x) y N<h<k, entonces k−h>D.** En particular S(x) tiene densidad superior cero, incluso en intervalos trasladados de longitud creciente. Esta vez la prueba completa en [DesfasesAislados.lean](DesfasesAislados.lean) no usa ningún certificado de Pandas. Se comprueba la separación en Lean. La afirmación de densidad se sigue contando a lo sumo N+2+X/(D+1) elementos en un intervalo de X enteros y dejando crecer D.

1. Fije y. Si su trayectoria nunca encuentra la de x, no puede aparecer en una U que cumpla (1). Si T^r y=T^s x y x_b(j)=y, avance (1) en j+r pasos y esta otra cita en t. Resulta T^(h+t+j+r) x=T^(s+t) x, luego h+j+r=s. Así h≤s. A partir de cierta fecha h, **toda** la trayectoria de cualquier U que cumpla (1) evita todos los valores inferiores a una altura dada. Además es inyectiva por tener una cola común con x.
2. Por [la suma de los ajustes](CLASES_DE_MARCA.md#el-error-acumulado-antes-de-un-encuentro), para cualquier ε>0 todas esas U tienen 0≤A_b(u)<ε a toda fecha u cuando h es suficientemente grande. Aquí A_b(u)=ln[2^u(8x_b(u)+1)/3^q_b(u)].
3. Si h y h+d sirven para b y c, con d≥1 fijo, avance ambas citas hasta un mismo instante de x. Se obtiene x_b(u+d)=x_c(u) para algún u. Por ello

       A_b(u+d)−A_c(u) = d ln 2 − (q_b(u+d)−q_c(u)) ln 3.

   El valor absoluto de la derecha es al menos el mínimo de |d ln 2−j ln 3| para 0≤j≤d. Los enteros fuera de ese intervalo sólo aumentan la distancia al extremo más cercano. El mínimo es positivo porque 2^d es par y 3^j es impar. Tomar ε igual a ese mínimo contradice el paso anterior. Se excluye después cada d=1,…,D.

También vale la separación para las cimas Z(e)=3^e−1, e≥1, pues tres pasos desde Z(e) dan U(⌈e/2⌉). Para una trayectoria x que sí entra en 1, sirven en cambio todas las fechas h suficientemente grandes. Si T^h x=1 se usa U(1)=1. Si T^h x=2 se usa U(2)=10, que llega a 1 en cinco pasos, igual que la quinta imagen de 2. Por tanto fechas próximas a alturas arbitrarias excluirían la inyectividad. Falta obtener tales fechas en general y excluir por separado ciclos no triviales. La orientación h≥0 importa. Cuando la U empieza antes se necesita otro argumento.

## Si U empieza antes

Considérese ahora, con la misma hipótesis de inyectividad de x,

    T^t x = T^(h+t) U(b)    para algún t≥0,    h≥0.                 (2)

Llamamos altura inicial a x_b(h), el valor que tiene la U cuando x arranca. **Para todo D hay dos enteros B y K, dependientes sólo de x y D, con la siguiente propiedad.** Supóngase que b y c sirven en (2) para h y k con h<k≤h+D. Al menos una de esas dos U tiene altura inicial ≤B y para esa misma U la igualdad ya se da en t=K. Se permiten b,c y fechas de primera cita arbitrarios. En particular, para cualquier par de reuniones cuyo primer encuentro sobre x sea posterior a K, los adelantos distintos distan más que D.

La prueba está en [DesfaseInverso.lean](DesfaseInverso.lean), sin presupuestos de Pandas. Fije y. Si x_b(j)=y y T^r y=T^s x, al avanzar ambas citas se obtiene t+j+r=s+h+t. Por inyectividad j+r=h+s. Luego T^s x_b(h)=T^r y, de donde x_b(h)≤2^s T^r y. Si y nunca se reúne con x, no puede aparecer en b. Por tanto hacer suficientemente grande la altura inicial excluye todos los y de cualquier conjunto finito, **también en la parte de U anterior al arranque de x**.

Se aplica a los dos caminos la estimación de A del apartado anterior. Si ambas alturas superan cierto B, los ajustes son uniformemente menores que la separación logarítmica para todas las diferencias 1,…,D. Esto imposibilita la cita doble. Para cada y≤B que coincida alguna vez con x a reloj común se elige una fecha de coincidencia. El máximo K de esas fechas, o cero si no hay ninguna, sirve para todas por persistencia. La selección de B y K es existencial.

Se deducen dos restricciones.

* Si U(b)>B·2^h, su altura inicial supera B porque cada paso divide a lo sumo por dos. Por ello los h de (2) con 9^b>8B·2^h+1 quedan separados por más que D.
* Si hay pares de adelantos distintos a distancia ≤D con el menor arbitrariamente grande, entonces **un único sitio fijo T^K x tiene infinitos índices b como antepasados U(b)**. En efecto, llega alguna U de cada par a ese sitio en h+K o k+K pasos. Una misma U no puede llegar dos veces, porque eso haría periódica una cola de x. En particular, si cada sitio de x tiene sólo un número finito de antepasados de esa forma, los adelantos también terminan separados por más que cualquier constante.

El último caso deja una pregunta concreta. ¿Puede un valor de una trayectoria inyectiva tener infinitos antepasados de la forma (9^b−1)/8? Los resultados de finitud de clases a reloj común no excluyen una sucesión de llegadas a un mismo sitio con relojes muy distintos.

## Densidad cero también cuando U sale antes

Fije cualquier entero x>0. Sea A(x) el conjunto de adelantos h≥0 para los que (2) tiene solución con b≥1 y t≥0. Se cuenta cada h una sola vez, por muchos b que lo consigan.

**Si la órbita de x es inyectiva, A(x) tiene densidad natural cero. Si la órbita repite un valor y comparte futuro con algún U(b), A(x) contiene una progresión aritmética infinita.** Por consiguiente, entre los x que comparten futuro con algún centro, la densidad nula de los adelantos caracteriza exactamente la inyectividad. En particular se aplica a cada U(i), tomando el propio i como centro. No distingue el ciclo de 1 de otros ciclos hipotéticos.

Para una órbita inyectiva, dos miembros b y c de una misma clase sólo pueden aportar el mismo adelanto. Si sirven con h y k a tiempos t y u de x y comparten marca en m, avance el primer encuentro k+u+m pasos y el segundo h+t+m. Las U quedan en el mismo sitio al mismo tiempo. Por inyectividad de x se obtiene t+k+u+m=u+h+t+m, luego h=k.

Sea P(H) el número de principales positivos menores que H. Para cada D≥1 existe B tal que para todo H>B

    D · # (A(x) ∩ [0,H)) ≤ D · P(H) + H + D.

En efecto, para los adelantos con algún testigo b<H, elija uno y asigne el mínimo de su clase. Ese mínimo es menor que H y la aplicación es inyectiva por el párrafo anterior. Para los demás, un testigo tiene b≥H>h. De U(b)≥4^(b−1) se sigue x_b(h)≥2^(b−1)≥b>B. Por la separación de las alturas altas, no puede haber dos adelantos de este tipo en un mismo bloque de D enteros consecutivos. Esto da la desigualdad. La [cota de marcas nuevas](NUEVAS_MARCAS.md#el-borde-de-un-período) implica P(H)=O(H/√log H). Se deja crecer H con D fijo y después D. No se deduce una tasa global de esa forma para los adelantos porque B depende de D y x.

Para la recíproca, si T^r x=T^s U(b) y la órbita de x es periódica de período p≥1 a partir de la entrada i, tome t=r+i. En el centro U(b) se puede añadir cualquier número de vueltas de p pasos a partir de s+i. Todos los adelantos h=s−r+pj con j≥r sirven en (2). La progresión da densidad inferior al menos 1/p. Sólo se necesita que exista un b en la componente. Sin esa condición A(x) podría ser vacío en el caso periódico.

[DensidadAdelantos.lean](DensidadAdelantos.lean) prueba la inyección, la cobertura, la separación por bloques, la progresión y la equivalencia tomando como hipótesis P(H)=o(H). Esa hipótesis viene de la estimación escrita de [Cigarras](../revision20261210/CIGARRAS_ORDEN_DE_LA_COLA.md) aplicada a vecinos. El argumento de densidad no excluye que haya pares cercanos de adelantos arbitrariamente lejos.
