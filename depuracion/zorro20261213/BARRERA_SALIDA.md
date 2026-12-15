# Ratón y Leonas · Cuánto aportan los pares después de la salida

15 de diciembre de 2026 · [Tandas](TANDAS.md) · [Rama inicial](RAMA_IMPAR.md) · [Rigidez](RIGIDEZ_SALIDA.md) · [Seis umbrales](UMBRAL_35.md)

**Después de salir por el primer par, las tres reglas afines pueden seguir bloqueadas durante tantas alternancias de paridad como se pida.** Hay ejemplos en cada una de las 6800 clases. La posición de los pares permite demostrarlo con una suma. El valor 3 es un borde exacto en el conjunto de clases.

## Qué se compara para un mismo origen

En positivos, T divide el par por dos y lleva el impar a (3x+1)/2. Los relojes parten de cero y continúan tras el 1. El peso cuenta las entradas impares antes del corte. Sea n en una de las [6800 clases](QuinceMenos.lean) módulo 589824. Escribir

    X=T¹⁶(n)+1=2ˢq,     q impar,     p=peso₁₆(n)+2≥13.
    W=3ˢq,    x=W−1=T^(16+s)(n).

Fijar h≥1 pasos desde x, con u impares y E=h−u pares. Sean H=16+s+h, P=p+s+u y z=Tʰ(x). La hipótesis de longitud será **s≥4E+17**. Con los índices i de las entradas pares desde x, contando desde cero, y uᵢ el peso anterior a i, formar

    A = Σ 2ⁱ/3^(uᵢ) = D/3ᵘ,    D=2ʰ(z+1)−3ᵘW.

El primer término es uno porque x es par. En la coordenada aumentada en uno cada paso impar multiplica por 3/2 y cada par suma una unidad antes de dividir por dos. De ahí la fórmula y el hecho de que A nunca disminuya.

- **Si A<3**, en todos los cortes de 16+s+1 a H inclusive fallan F, C₁ y C₂. Ningún visitante menor admisible alcanza el centro, ni su derecho 3z+1 ni su derecho 3z+2 en el corte respectivo.
- **Si A=3**, ya puede servir F. En la clase 91, n=24954998095963, s=25 y h=2, el centro tiene dos pares y se reúne con 22484858437631 en 425826708357272807. Los relojes son 43 y 27. [Lean](IgualdadSalida.lean) comprueba que la visita se eleva a toda la progresión.
- **Para decidir F**, basta examinar los vecinos de niveles 1 a E. En cada nivel admitido se exige únicamente que el vecino y el centro se encuentren tras los mismos h pasos desde la salida. El propio encuentro fuerza la igualdad de pesos compensados.

Por [la identidad de pendientes](RAMA_IMPAR.md#qué-obliga-una-sola-familia-afín), un visitante de exponente Q hacia y al corte H debe empezar en un m positivo menor que n y satisfacer

    Tʲ(m)=y,    w=pesoⱼ(m)≤Q,    2ʲ3^(Q−w)≤9·2ᴴ.

La propiedad se llama [Listo](ListoAfin.lean). También basta, por elevación, para visitar y+3^Q·t desde un menor afín de n+9·2ᴴt para todo t≥0. Para el centro Q=P, para los derechos Q=P+1. F y las dos ternas C₁, C₂ requieren respectivamente una visita al centro o dos visitas a los lados. La obstrucción se refiere a estas fórmulas. Quedan libres otros tipos de encuentro y otros tiempos.

## El criterio por vecinos

Escribir Yₖ=W/3ᵏ−1 para 1≤k≤E. Para decidir si se admite el nivel k se usa un único corte fijo.

1. Si k≥8 está admitido. También si p+12−k<22.
2. En los demás casos se pide Listo para el mismo n, en H=28, con exponente p+12−k y objetivo aumentado 3^(12−k)X/4096. Sólo hacen falta relojes hasta 31, pues 2ʲ≤9·2²⁸. La prueba usa el orden del visitante con el mismo n.

Entonces F en H equivale a que en algún nivel admitido se tenga **Tʰ(Yₖ)=Tʰ(x)**. Esto extiende el [ensayo de 21 pasos](RIGIDEZ_SALIDA.md#el-ensayo-de-21-pasos-agota-f-en-la-cola). No se supone un plazo fijo para toda la familia. Al aumentar h cuenta el número de pares, que puede permanecer constante.

**Por qué basta el corte 28.** Si existe el visitante, la [rigidez](RigidezVecino.lean) obliga a separar sus últimos h pasos. Con v impares del visitante en ellos, queda una visita al sitio aumentado 3ᴸq con L=s+u−v, en el corte 16+s y con exponente p+L. El presupuesto da s−E≤L≤s+6. Poner k=s−L, que de momento puede ser negativo.

Cuando k≤7 y p+12−k≥22, [el retorno al ancla](RigidezAncla.lean) deshace s−12 entradas impares. En sentido inverso se prolonga esa cantidad de pasos. Cuando k≥8 sirve [el visitante explícito](ListoAfin.lean). En el caso que queda, w=p−2 cumple 11≤w≤k+7 y k≤7. Se tiene 8·3ʷ≤5·2^(16+k) y 2¹⁶X≤3ʷ(n+32). Como s≥17 implica n≥55, el visitante X/2ᵏ−1 es positivo y menor que n y su pendiente cabe. [Disponibilidad](Disponibilidad.lean) demuestra la equivalencia sin consultar la lista de padres.

**Por qué se excluyen los niveles de −6 a 0.** Para 0 y −1 se usa [la rama inicial](RamaFinal.lean). Para k=−d con 2≤d≤6 se puede volver desde 28 hasta 16. En cada paso el destino vale −1 módulo 27, hay al menos tres impares en el visitante y sobran a lo sumo seis pares. La [última entrada forzada](RamaImpar.lean) permite deshacer un impar más. Al llegar a 16 se pide una visita al sitio aumentado 3ᵈX con exponente p+d. La comprobación por [inversas](AltosCortes.lean) se hace sobre el representante r del padre. Cambiar el índice en esa clase suma un múltiplo de 3^(p+d) al sitio, justo el factor que permite elevar la exclusión. [La reducción](AltosReduccion.lean) y [los cuarenta tramos](AltosLotes.lean) certifican los cinco niveles en cada clase.

**Por qué se puede omitir el peso en el encuentro.** Para cualquier y, el valor 2ʰ(Tʰ(y)+1) dista de 3^pesoₕ(y)(y+1) a lo sumo 3ʰ. En un encuentro de un vecino con el centro los términos principales son potencias de tres por el mismo q. Si fueran distintos, al ser s+u>h distarían más de 3ʰ. Como los errores son no negativos, esto es imposible. [EncuentroVecino](EncuentroVecino.lean) formaliza el argumento. En [SalidaInferior](SalidaInferior.lean) se ensamblan ambas direcciones.

## La suma necesaria para cada lado

La rigidez se aplica también a un objetivo y con exponente p+s+U siempre que su error

    B=2ʰ(y+1)−3^(s+U)q

esté entre 0 y 3ʰ y se cumpla s≥4(h−U)+17. En [objetivo](RigidezVecino.lean) las dos cotas de distancia sólo necesitan ese intervalo. Una visita exige entonces un nivel inferior k≥1 con v=U+k impares en sus h pasos finales. El primer paso desde ese vecino es par, pues su valor aumentado es impar. Él solo aporta 3ᵛ al error B. Por tanto

    B ≥ 3^(U+k) ≥ 3^(U+1).

[La misma prueba](BarreraSalida.lean) obtiene 3^(U+K) si también faltan todos los niveles de 1 a K−1 entre los admitidos. Basta considerar K de 1 a 8.

Para el centro U=u y B=D. Para los derechos U=u+1 y los errores son 3D−2ʰ y 3D. Todos pertenecen al intervalo necesario. En efecto, D≥2^(h−1) por inducción desde el primer par. Además D≤3ᵘ(2ᴱ−1) por [la cota de los pares](RigidezDemora.lean), y 2ᴱ−1≤3^(E−1) para E≥1. [SumaSalida](SumaSalida.lean) comprueba estas desigualdades. Si A<3, en los tres casos B<3^(U+1). Se excluyen así las tres visitas. Como el número de pares y la suma normalizada no disminuyen, la exclusión cubre [todos los prefijos del mismo origen](PrefijosSalida.lean).

## Tantas alternancias como se pida

Para cada E≥1, cada s≥4E+17 y cada uno de los 6800 padres imponer

    11W+27 ≡ 0 módulo 2^(4E).

Se obtiene una progresión infinita de paso 589824·2^(s+4E). En el padre al subir su índice en una unidad, X aumenta en 3ᵖ. Tras fijar 2ˢ∣X, el paso de q es 3ᵖ y el de 11W+27 es impar. La nueva condición fija un único residuo y fuerza q impar. Entre las salidas de longitud s exacta en el padre ocupa 2^(1−4E) en densidad natural relativa.

Cada bloque de cuatro entradas desde x empieza en un par y continúa con tres impares. En efecto x≡14 módulo 16 y

    T⁴(x)=(27x+38)/16,    11(T⁴(x)+1)+27=27[11(x+1)+27]/16.

Se repite E veces. Los pares están en los índices 0,4,…,4(E−1). De ahí

    A=1+16/27+…+(16/27)^(E−1)=(27/11)(1−(16/27)ᴱ)<3.

[La construcción](BloquesSalida.lean) obtiene ejemplos por encima de cualquier límite de origen y [el cierre](BarreraFinal.lean) excluye las tres visitas hasta el final de los bloques. Un solo patrón de paridades, incluso muy largo, no describe por sí mismo el destino del entero. Ningún positivo satisface 2^(4E)∣11W+27 para todo E con W fijo.

## Reproducción

Lean 4.32.2. Partir de los módulos de [CorteExacto](CORTE_EXACTO.md#reproducción) recompilando desde RigidezVecino para incluir el lema general sobre objetivos. Desde esta carpeta y con las dependencias en LEAN_PATH, ejecutar lo siguiente.

```bash
for i in Disponibilidad CriterioVecinos EncuentroVecino SumaSalida BarreraSalida AltosCortes AltosLotes AltosReduccion BloquesSalida PrefijosSalida SalidaInferior IgualdadSalida BarreraFinal
do
    lean -j1 -o "$i.olean" "$i.lean" || break
done
```

Los módulos anteriores se comprobaron sin axiomas adicionales a propext, Classical.choice y Quot.sound. El [control por trayectorias](verificar_copa17.py) coteja las progresiones con E igual a 1, 4, 17 y 64 en los 6800 padres. Los [dos lados](COPA_17.md) amplían el criterio de encuentros a las ternas.

En el caso de los bloques, [la prueba por posiciones](BLOQUES_SIN_TOPE.md) permite fijar s=1 para cualquier E. El umbral es mínimo para una afirmación uniforme sobre los 6800 padres.
