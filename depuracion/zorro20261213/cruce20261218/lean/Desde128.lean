import BasesAltas
import Letras
import Raices

/-!
  Ratón y Leonas. Se descargan los casos pequeños de todos los padres.
  El adelanto del lado que tiene reunión con el centro no limita la
  espera posterior a las fechas de consulta.
-/
namespace Raices
open QuinceMenos Reinicios Salidas IgualdadIdentitaria PrecioLateral Precio

theorem sin_socio {n : ℕ} (hn : 0 < n) : Minimo n ↔ ¬Baja n := by
  constructor
  · rintro a ⟨m,hm,d,e⟩
    exact (a.2 _ hm e).not_gt d
  · exact fun h => ⟨hn,fun y hy e => le_of_not_gt fun d => h ⟨y,hy,d,e⟩⟩

theorem borde {n : ℕ} (h : 1 < n) (hn : Minimo n) : 75497472 ≤ n := by
  have a := (obligado hn h).2
  by_contra! hc
  have q : n/MF < 128 := by change n/589824 < 128; omega
  obtain ⟨j,_,d⟩ := BasesAltas.verifica a q
  rw [show Cota.inicio (n%MF) (n/MF) = n from Nat.mod_add_div n MF] at d
  exact (hn.2 _ (BasesPadres.positivo _ _ hn.1) (adelante _ _)).not_gt d

theorem intervalo128 {x : ℕ} (hx : 0 < x) (h : x < 75497472) : LlegaA1 x := by
  obtain ⟨n,hn,e,d⟩ := existe hx
  have u : n=1 := by
    have := hn.1
    by_contra! ne
    have := borde (by omega : 1<n) hn
    omega
  exact (llega_a_1_iff _).mpr (by rwa [u] at e)

theorem visita_centro {n m j k : ℕ} (hn : 1<n) (hm : 0<m)
    (hj : j≤8192) (hk : k≤8192)
    (e : iterar j n=iterar k m)
    (p : 3^peso j n*2^k < 3^peso k m*2^j) : Baja n := by
  by_contra h
  have v := borde hn ((sin_socio (by omega)).mpr h)
  exact h (Precio.baja (by omega) hm hj hk e p)

theorem visita_lado {n m j k s : ℕ} (hn : 1<n) (hm : 0<m)
    (hj : j≤8192) (hk : k≤8192) (esc : Elige (iterar j n) s)
    (e : iterar k m=lado (iterar j n) s)
    (p : 3^(peso j n+de s)*2^k < 3^(peso k m+iz s)*2^j) : Baja n := by
  by_contra h
  have v := borde hn ((sin_socio (by omega)).mpr h)
  exact h (PrecioLateral.baja (by omega) hm hj hk esc e p)

theorem margen_izquierdo {n j : ℕ} (hn : Minimo n) (h : 1<n)
    (e : Elige (iterar j n) 0) : 3*n ≤ iterar j n := by
  have u := hn.2 _ (BasesPadres.positivo j _ hn.1) (adelante j _)
  have w := borde h hn
  obtain ⟨i,hi⟩ := alcanza e
  change iterar i (iterar j n) = iterar i (iterar j n/3) at hi
  have := hn.2 (iterar j n/3) (by omega)
    (encuentro (i:=j+i) (j:=i) (by rw [sumar,hi]))
  omega

#print axioms sin_socio
#print axioms borde
#print axioms intervalo128
#print axioms visita_centro
#print axioms visita_lado
#print axioms margen_izquierdo
end Raices
