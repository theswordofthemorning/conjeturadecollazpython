# Camaleonas, Ratón y Vicuñas · La quinta salida

[Fase 3](../../FASE_3_EL_ZORRO_DE_3_COLLATZ.md) · [Recorrido](RECORRIDO.md) · [Lean](DosSalidas.lean) · [Control independiente](control_salidas.py) · [Evidencia](evidencia_salidas.txt)

**En la vuelta 24 una visita recupera el bit que acaba de exigir la prueba de descenso. En la vuelta 30 hace falta la otra visita.** El conjunto certificado por las dos visitas sigue siendo el mismo. El testigo elegido sí cambia. Los dos umbrales son locales a esta familia y estos relojes.

## Qué comparamos

En positivos iteramos T(n)=n/2 para pares y (3n+1)/2 para impares, incluso tras pasar por 1. Fijamos k≥1 y variamos u impar positivo con densidad natural relativa. Escribimos

    n = 8ᵏu−5,     y = T^(3k)(n) = 9ᵏu−5.

Se copian k vueltas impar–impar–par de −5 y luego la entrada y es par. Cada vuelta produce un aumento neto y los dos pasos impares suben. Ningún sitio hasta 3k ha bajado del origen. El reloj adicional se cuenta desde y. Se mide si hubo **algún** descenso estricto antes del límite, incluido el último paso. El mapa u↦y permuta los restos impares sobre los pares módulo cada potencia de dos. El emparejamiento entre distintas k se hace por el resto de y. Imponer además cualquier resto de u módulo un entero impar conserva los pesos.

## Primera medición con la fórmula de descenso

| Vueltas | Hasta 1 paso | Hasta 2 | Hasta 3 | Ganancia del tercero |
|---|---:|---:|---:|---:|
| 1–5 | 1 | 1 | 1 | 0 |
| 6–8 | 0 | 1/2 | 3/4 | 1/4 |
| 9–11 | 0 | 1/2 | 1/2 | 0 |
| 12–17 | 0 | 0 | 1/4 | 1/4 |
| ≥18 | 0 | 0 | 0 | 0 |

**Prueba escrita.** Tras j mitades consecutivas hay descenso si y sólo si (2ʲ8ᵏ−9ᵏ)u>5(2ʲ−1). Para j=1,2,3 el coeficiente supera el lado derecho hasta k=5,11,17 respectivamente y después se hace negativo. En el intervalo positivo basta comprobar los extremos, pues para C fijo la diferencia sucesiva de C·8ᵏ−9ᵏ tiene el signo de 7C−8(9/8)ᵏ, que sólo puede pasar de positivo a negativo. Para la segunda mitad se requiere u≡1 mod 4 y para la tercera u≡5 mod 8. El otro posible primer descenso al tercer paso tiene paridades par–impar–par, u≡7 mod 8 y valor (3y+2)/8. Requiere (8·8ᵏ−3·9ᵏ)u>27, válido hasta k=8 e imposible después. Una última entrada impar nunca da un primer descenso.

La ganancia que reaparece corresponde a una clase distinta. En 6–8 entra 7 mod 8 y en 12–17 entra 5 mod 8. La tabla inicial de la conversación llegaba hasta k=20 por muestreo. La desigualdad da el resto de la última fila.

## Segunda medición con los dos tipos de prueba

D significa descenso hasta el paso adicional 5. I se activa si y≡16 mod 32 y P si y≡0 mod 32. Son las visitas construidas abajo. Se reporta sólo lo que certifican las reglas especificadas. En cada casilla se da la fracción y el mínimo de bits **libres** para decidir su pertenencia por congruencia. El bit par de y está fijado.

| Vueltas | D | D o I | D o I o P |
|---|---:|---:|---:|
| 21–23 | 1/8 con 3 | 1/8 con 3 | 1/8 con 3 |
| 24–29 | 1/16 con 4 | 1/8 con 3 | 1/8 con 3 |
| ≥30 | 0 con 0 | 1/16 con 4 | 1/8 con 3 |

Para k≥21, una sola entrada impar entre las j≤5 posteriores impide el descenso en ese j, pues 3·9ᵏ>32·8ᵏ y Tʲ(y)≥3y/32>n. Las cuatro y cinco mitades dan los umbrales 23 y 29 por la misma desigualdad. Así D selecciona sucesivamente los restos {0,16}, {0} y ∅ módulo 32. Una sola clase no vacía de las dos requiere el quinto bit para separarlas. Juntas bastan cuatro bits totales, pues su unión es y≡0 mod 16. En cada caso hay ejemplos en todas las continuaciones de los restos por invertibilidad.

Entre 23 y 24 el aporte de I varía de 0 a 1/16. Entre 29 y 30 pasa lo mismo con el aporte de P sobre D o I. Una prueba que no decide nada requiere cero bits. Por eso hay que conservar a la vez la masa y el número de cifras. Para *elegir* entre los visitantes de P e I se sigue consultando la quinta cifra.

## De una visita anterior a una reducción de tamaño

[Vicuñas](../revision20261210/SALIDAS_DEL_CICLO.md) ya daba la cobertura de las dos continuaciones de cuatro mitades para vueltas largas y clasificaba primeras visitas equilibradas. [Ratón](../raton20261212/METODOS_PARA_X.md#ensayo-en-las-quince-clases-del-ratón) usaba la salida impar con un menor que imita a −1. Aquí quitamos divisiones iniciales de visitantes y permitimos relojes distintos. Buscamos que el menor sea pequeño. No reclamamos primera visita ni mínimo entre todos los visitantes.

**Para todo k≥1**, si y=16v, hay un m positivo menor con T^(3k+5)(n)=Tʲ(m), 4m≤n+1 y, para k≥2, **8m<n**. El sitio común es T(v).

| v | m | j | Valor x de m cinco pasos antes | Últimas paridades |
|---|---|---:|---|---|
| par (P) | 8^(k−1)u−5 | 3k+2 | 9^(k−1)u−5 | 00011 |
| impar (I) | 2^(2k−1)u−1 | 2k+4 | 3^(2k−1)u−1 | 01100 |

En P, m=(n−35)/8, a partir del visitante de Vicuñas a distancia 35. En I, m=(n+5−2^(k+1))/2^(k+1). Cada potencia de dos que se retira del origen ahorra una división. El borde k=1 en P da u≡13 mod 16. En ambas filas la regla de [traslado](../raton20261212/PuenteFases.lean) hasta x y las igualdades respectivas 9(x+5)=16v+5 y 3(x+1)=16v+5 fuerzan las paridades y la reunión.

## Transferencia a −17

Fijar k≥1 y u positivo. Sean n=2048ᵏu−17 e y=T^(11k)(n)=2187ᵏu−17. **Si y=256v**, en las dos continuaciones hay 0<32m<n con T^(11k+9)(n)=Tʲ(m)=T(v). El reloj del menor ahorra al menos cinco pasos. Bajo la ley impar, el dominio y≡0 mod 256 tiene peso 1/128 a k fijo. La rama de [Ratón](../raton20261212/METODOS_PARA_X.md#ensayo-en-las-quince-clases-del-ratón) pedía y≡64 mod 128. Aquí se certifica otra familia.

| v | m | j | Valor x de m nueve pasos antes | Últimas paridades |
|---|---|---:|---|---|
| par | 2^(11k−5)u−41 | 11k+4 | 3^(7k−4)u−17 | 000011011 |
| impar | 2^(7k−3)u−1 | 7k+6 | 3^(7k−3)u−1 | 010101100 |

En la primera fila se empieza en la fase −41, cinco pasos después de −17, con cuatro impares eliminados. El visitante es (n−1295)/32. En la segunda se usa la subida de −1. Las igualdades 81(x+17)=256v+17 y 27(x+1)=256v+17 dan x≡432 y 66 mod 512 respectivamente, y las palabras indicadas llevan a T(v). La última fila ahorra 4k+3 pasos. Estas reducciones no garantizan que el menor siga en la familia original.

## Reproducción

Desde la raíz, sin Mathlib, en una carpeta temporal para los módulos compilados.

```bash
export LEAN_PATH=$(mktemp -d)
(cd depuracion/raton20261212 && lean -o "$LEAN_PATH/Salidas.olean" Salidas.lean && lean -o "$LEAN_PATH/PuenteFases.olean" PuenteFases.lean)
cd depuracion/zorro20261213
lean --version
lean DosSalidas.lean
python3 -B control_salidas.py --vueltas 36 --maximo 257 --por-clase 16
```

El control afín comprueba los 16 restos impares de u módulo 32 para cada k de 1 a 36 con el coeficiente y el término constante de cada clase. Por separado se iteran 4644 orígenes para los descensos y 1152 parejas por ciclo para las visitas, incluidos los menores representantes. Las fracciones y la minimalidad de cifras se justifican por escrito.

Lean 4.32.2 verifica las ocho declaraciones de DosSalidas, incluidas `Zorro.cinco` y `Zorro.diecisiete`, con propext, Classical.choice y Quot.sound. La siguiente observación estudia [otra clase del −5 con tres cimas](TRES_CIMAS.md).
