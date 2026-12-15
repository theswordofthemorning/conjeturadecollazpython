# Ratón y Leonas · Cuándo un visitante tiene que pasar por un vecino

15 de diciembre de 2026 · [Rama de entrada](RAMA_IMPAR.md) · [Ensayo de ocho vecinos](SALIDA_OCHO.md) · [Primer corte exacto](CORTE_EXACTO.md)

**Resultado.** En una salida larga, una visita directa afín a un sitio posterior obliga a pasar por un vecino preciso del primer par. La longitud suficiente depende sólo del número de entradas pares posteriores. Por eso se pueden admitir tantos impares adicionales como se quiera sin cambiar la longitud inicial.

Usamos T en positivos, con x/2 en el par y (3x+1)/2 en el impar, desde tiempo cero y sin detenerlo en 1. Sean

    X=T¹⁶(n)+1=2ˢq,  q impar,   x=T^(16+s)(n)=3ˢq−1,
    p=peso₁₆(n)+2,   u=pesoₕ(x),   E=h−u.

El peso cuenta las entradas impares antes de aplicar los pasos. Las dos unidades añadidas a p vienen del factor 9 en el módulo M=9·2^(16+s+h). Si n pertenece a las 6800 clases pendientes, p≥13. F pide un menor afín sobre toda la progresión n+Mt que alcance el centro en un reloj propio fijo J. En el instante 16+s+h del centro, cualquier solución tiene que cumplir

    Tᴶ(m)=Tʰ(x),    peso(J,m)≤p+s+u,    2ᴶ·3^(p+s+u−peso(J,m))≤M,

Estas son las condiciones de [Alcanza](RamaImpar.lean). Se deducen de dos evaluaciones de la misma fórmula y se aplican incluso si se dejó libre la paridad del visitante. Con 0<m<n también bastan, pues la última expresión es la pendiente del visitante y la [elevación](ListoAfin.lean) conserva la visita.

## El punto obligado

Si p≥13 y s≥4E+17, se tiene J=j+h con j≥0. Poner y=Tʲ(m), v=pesoₕ(y), k=v−u y B=s−k. Entonces

    y+1=3ᴮq,    pesoⱼ(m)≤p+B,    2ʲ·3^(p+B−pesoⱼ(m))≤9·2^(16+s).

El visitante pasa por (x+1)/3ᵏ−1. Para k negativo la división multiplica. La restricción de pendiente implica k≥−6. En los restos de Ratón, k=0 obligaría a m=n y k=−1 tampoco da visita, por [la rama impar](RAMA_IMPAR.md). Los demás valores requieren examen. La prueba aprovecha el argumento de inversión de [margen variable](../raton20261212/MARGEN_VARIABLE.md#reducir-las-visitas-restantes-a-un-corte), aquí con el coste afín y un único origen.

## Demostración

1. La desigualdad 72·2ˢ·3ᴱ<3ˢ vale si s≥3E+11, pues 72·2¹¹<3¹¹ y 24<27. Si J<h, comparando potencias y usando peso(J,m)≤J se obtiene 3^(p+s)≤9·2^(16+s)·3ᴱ. Contradice la desigualdad. Al separar los últimos h pasos se cancelan sus potencias de dos. Se obtiene la cota de pendiente anterior y w=pesoⱼ(m)≤p+B. Con e=j−w, reemplazar 3 por 2 en la cota da e≤19−p+k≤E+6.
2. Para toda entrada z con peso g en h pasos se tiene 0≤2ʰ(Tʰ(z)+1)−3ᵍ(z+1)≤3ʰ. En efecto el término de error se triplica al leer impar y se incrementa en 2ⁱ al leer par en el tiempo i. Las imágenes de x e y coinciden. Por tanto, con D=|y+1−3ᴮq|, se tiene 3ᵛD≤3ʰ, ya que B+v=s+u.
3. Si D>0 y c=min(w,B), al retroceder c impares y como máximo e pares se obtiene 3ᶜ≤2ᶜ·3ᵉD. En cada inversa impar la diferencia se multiplica por 2/3. En una inversa par, la nueva diferencia en valor absoluto es a lo sumo el triple de la anterior. La referencia se duplica en el par y se multiplica por 2/3 en el impar. Sigue entera hasta completar c. Una diferencia no nula sigue siendo no nula.
4. Multiplicar por 2^(p+e)·3^(B−c+v). Como w≤p+c, se pueden cambiar factores 2 por factores 3 para mayorar el lado derecho. Con la pendiente y la cota de D resulta

       2^(p+e)·3^(s+u) ≤ 2ʲ·3^(p+B−w)·3ᵉ·3ᵛD ≤ 9·2^(16+s)·3^(e+h).

   Esto exigiría 3^(s−e)≤72·2^(s−e)·3ᴱ. Pero s−e≥3E+11. Queda D=0.

[RigidezSalida](RigidezSalida.lean) demuestra las dos cotas de distancia. [RigidezCoste](RigidezCoste.lean) formaliza las desigualdades enteras. [RigidezVecino](RigidezVecino.lean) prueba el teorema `rigidez`. Los relojes de los dos orígenes pueden ser distintos. Una visita individual que no cumpla el presupuesto de pendiente queda fuera del enunciado.

## El ensayo de 21 pasos agota F en la cola

Tomar s≥101. Basta para todo E≤21. En la población de Ratón, con una clase y una salida impar W=3ˢq módulo 2²¹, la [prueba de los ocho vecinos](SALIDA_OCHO.md#cómo-se-eligieron-los-vecinos) es ahora necesaria y suficiente para F en el corte 16+s+21. Se obtiene exactamente la misma fracción 1486265934/7130316800 a cada longitud s≥101. Esta afirmación combina el teorema anterior con dos controles finitos.

**Niveles k hasta 7.** Para k entre −6 y −1 y para los k entre 1 y 7 que carecen de visitante en el padre, volver a s=12. El exponente del destino es P=p+12−k. En los casos examinados P≥22. El destino aumentado es 3^(12−k)q₁₂, divisible por 243. Al prolongar a s=12+a el destino aumentado es 3ᵃb con b=3^(12−k)q. Una visita admisible hacia ese sitio se reduciría a una visita hacia 2ᵃb−1 con exponente P en el corte 28.

Para verlo, cada paso adicional admite a lo sumo nueve pares inversos y exige al menos seis impares. Una primera inversión par desde −1 módulo 729 no permite completar seis impares con ese presupuesto. [RigidezAncla.lean](RigidezAncla.lean) verifica el árbol de inversas y la reducción por inducción. El punto al volver al corte 28 es el del mismo n, pues q₁₂=2ᵃq. El [control](control_anclas.py) obtiene [cero visitas](evidencia_anclas.txt) en todas las filas indicadas, por inversas unitarias y por bloques. La integralidad de cada inversa impar se decide sobre el término constante mientras quede exponente. Así se controlan todos los orígenes de cada progresión, incluidos los de índice positivo.

**Niveles superiores.** Ambos sitios de la salida empiezan pares, por lo que k≤20. Para k=8 todo padre tiene visitante. Con k=9 sólo se obtiene W=582541, ya cubierto por k=8. De 10 a 20 no hay reunión por peso y valor, comprobado con dos recorridos. Para k positivo con visitante disponible, éste se prolonga s−k pasos impares desde X/2ᵏ−1 hasta el sitio exigido por el teorema. La igualdad de los pesos compensados y del valor en el corte posterior es precisamente la condición de llegada para toda la clase. Queda probada la equivalencia con F en esta cola. El [corte de 29](CORTE_EXACTO.md) permite comparar esa exigencia con una reducción por la copa.

## Evidencia

Lean 4.32.2 verifica los lemas generales y la reducción al corte 28. La clasificación de los 6800 padres y los conteos a 21 son cálculos enteros reproducibles, fuera de Lean. Para compilar, seguir [la secuencia de módulos](CORTE_EXACTO.md#reproducción). En la misma carpeta, con Python 3 y NumPy, ejecutar el control de los casos adicionales.

```bash
python3 -B control_anclas.py --directorio .
```
