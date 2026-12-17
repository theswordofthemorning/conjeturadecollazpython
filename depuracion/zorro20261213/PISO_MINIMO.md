# Ratón, Leonas, Cigarras y Vicuñas · Límites inferiores en todas las ramas de un mínimo

16 de diciembre de 2026 · C141, B132 y A131 · [PisoMinimo](PisoMinimo.lean) · [Evidencia](evidencia_barrera.txt)

En T positivo, el código 2k representa 9k+2 y 2k+1 representa 81k+20. Sea v>0 con ⌊v/2⌋<L y sin conexión a un [elegido](INDUCCION_IMPARES.md) menor en Red(L,H). Cada a=Tⁱ(origen v), 0≤i≤H, y cada descendiente suyo por bajadas P,D,R,V satisfacen

    2a ≥ 3v,
    a≡1 (mod 3)  ⇒  a ≥ 3v+1.

En particular rigen en cada posición hasta H aunque la órbita creciera luego indefinidamente.

## Prueba

Para un entero a positivo llamamos Respeta v a a que cada terminal s de sus bajadas tiene índice distinguido l con v≤2l. El [índice](AISLAMIENTO_RED.md) cumple s=3l o s=6l+1. Si 2l<v, su código elegido es todavía menor o igual que 2l, está admitido y comparte la hoja desde la fecha inicial. Esto contradice la hipótesis del corte. La condición se hereda por concatenación de rutas. Se excluye así la hoja uno y el argumento del [descenso por hoja](MARCAS_ANIDADAS.md) da 2a≥3v, pues existe una hoja s≤a.

Si a≡1 módulo tres es terminal, sólo cabe la forma 6l+1. Si baja por P o V, el hijo b≤a/2 cumple 2b≥3v y a no puede igualar 3v. R es imposible. D conserva la clase uno y disminuye el valor. Por inducción fuerte se obtiene la segunda desigualdad.

## Uso

La condición heredada se impone a toda rama, incluso cuando el algoritmo de lectura elige sólo una. Permite controlar [el coste de separar hojas](RAMAS_MINIMO.md) sin estimación probabilística. Es necesaria. Un valor grande en una posición aislada no certifica persistencia.
