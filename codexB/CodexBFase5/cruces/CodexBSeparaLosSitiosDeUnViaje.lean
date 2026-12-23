import CodexBAlturaSegunLasCifras

/- Codex B · R286. A partir de 2h con 3^h(x+1)≤4^h,
   en la lista de inicios 0..k las palabras de k cifras
   son identificadores exactos de los valores de U. -/
namespace CodexBSeparaLosSitiosDeUnViaje
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo)
open CodexBPalabrasDeCincoLetras (mantiene cotas tiempo)
open CodexBPalabrasDeUnSoloViaje (acorta)
open CodexBFinDeLosTres (al_leer)
open CodexBCincoLetras (de_sitio)
open CodexBCuantasCifrasPuedenSubir (subidas cota gira indice positiva)
open CodexBCuatroCifrasHastaUnaAltura (corta_racha corre)
open CodexBAlturaSegunLasCifras (Umbral primero cabe corta agrega)
open CodexBUnPlazoMasCorto (texto copia)
open CodexBPrimerasPosicionesDeUnTexto (cuenta)
open CodexBCuantasPalabrasAntesDeVolver (Retorno)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y h i j d k : ℕ}
set_option maxHeartbeats 1550000

theorem corre_al_final (p : Sitio y) (l : y<2^k) (a : 0<d) (b : d≤k)
    (v : Igual y (U^[d] y) k) :
    ∃ r, k-d≤r ∧ r<k ∧ k-d+subidas y d≤r+1 ∧ cifra (U^[r] y)≠3 := by
  obtain ⟨u,t,f⟩ := corta_racha p l
  have g := acorta v (by omega : k-d≤k)
  have w : ∃ z, k-d≤z ∧ z<k-d+d ∧ cifra (U^[z] y)≠3 := by
    rcases lt_or_ge u (k-d) with e|e
    · exact corre a g e f
    exact ⟨u,e,by omega,f⟩
  rw [gira g]
  obtain ⟨r,m,n,e,h⟩ := indice y (k-d) d (positiva y _ _ w)
  exact ⟨r,m,by omega,e,h⟩

theorem hay (p : Sitio x) (g : Umbral x h) (b : 2*h≤k) (a : 0<d)
    (l : i+d≤k) (v : Igual (U^[i] x) (U^[d] (U^[i] x)) k) :
    ∃ r, h≤r+1 ∧ r<k ∧ i+subidas (U^[i] x) d≤r+1 ∧ cifra (U^[r] (U^[i] x))≠3 := by
  obtain ⟨r,m,n,e,u⟩ := corre_al_final (mantiene p i)
    (primero p g (by omega) (by omega)) a (by omega) v
  rcases le_or_gt h (r+1) with w|w
  · exact ⟨r,w,n,by omega,u⟩
  obtain ⟨s,f,t,z⟩ := corta p g b (show i≤h by omega)
  exact ⟨s,f,t,by omega,z⟩

theorem reconoce (p : Sitio x) (g : Umbral x h) (b : 2*h≤k) (a : 0<d)
    (l : i+d≤k) (v : Igual (U^[i] x) (U^[d] (U^[i] x)) k) :
    U^[i] x=U^[d] (U^[i] x) := by
  obtain ⟨r,f,t,e,u⟩ := hay p g b a l v
  have w := al_leer (v r t) u
  have m := (codigo (mantiene p i) (mantiene (mantiene p i) d) (n:=r)).mpr
    ⟨acorta v t.le,by
      rw [←de_sitio (mantiene (mantiene p i) _),←de_sitio (mantiene (mantiene (mantiene p i) d) _),w]⟩
  have z : 2^(r+1)≤9*2^tiempo (U^[i] x) r := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) (cotas _ _).1)
  apply Nat.ModEq.eq_of_lt_of_lt m ((primero p g f (by omega)).trans_le z)
  rw [←Function.iterate_add_apply,add_comm d i]
  have q : subidas x (i+d)≤r+1 := by rw [agrega]; have := cota x i; omega
  exact (cabe p g f q).trans_le z

theorem exacta (p : Sitio x) (g : Umbral x h) (b : 2*h≤k) (a : i<j) (l : j≤k) :
    CodexBPrimerasPosicionesDeUnTexto.Igual (texto x) i j k ↔ U^[i] x=U^[j] x := by
  rw [copia]
  constructor
  · intro v
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a.le
    rw [add_comm i d,Function.iterate_add_apply] at v ⊢
    exact reconoce p g b (by omega) l v
  intro v
  rw [v]
  exact fun _ _=>rfl

theorem cuadrado (p : Sitio x) (g : Umbral x h) (b : 2*h≤k) :
    cuenta (texto x) k k≤k ↔ Retorno x k := by
  rw [CodexBCuentaExactaDeVentanas.exacta le_rfl le_rfl,Nat.add_sub_cancel]
  exact ⟨fun ⟨i,j,a,u,v⟩=>⟨i,j,a,u,(exacta p g b a u).mp v⟩,
    fun ⟨i,j,a,u,v⟩=>⟨i,j,a,u,(exacta p g b a u).mpr v⟩⟩

end CodexBSeparaLosSitiosDeUnViaje
#print axioms CodexBSeparaLosSitiosDeUnViaje.corre_al_final
#print axioms CodexBSeparaLosSitiosDeUnViaje.hay
#print axioms CodexBSeparaLosSitiosDeUnViaje.reconoce
#print axioms CodexBSeparaLosSitiosDeUnViaje.exacta
#print axioms CodexBSeparaLosSitiosDeUnViaje.cuadrado

