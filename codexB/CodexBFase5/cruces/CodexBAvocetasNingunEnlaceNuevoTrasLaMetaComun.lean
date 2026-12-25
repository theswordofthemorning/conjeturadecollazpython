import CodexBAvocetasUnParametroParaTodoElMapa

/- Codex B · R2095 · Avocetas. El grafo con los dos relojes libres hasta H se conserva exactamente, aun contando las visitas posteriores a la primera llegada al uno. -/
namespace CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun
open Salidas (iterar sumar)
open CodexBAvocetasElRegresoDesdeElUnoTambienSeDeshace (regreso ciclo)
open CodexBAvocetasUnParametroParaTodoElMapa (Fila Carta sube corre termina iguales antes)

def Contacto (H x y : ℕ) := ∃d≤H,∃k≤H,iterar d x=iterar k y

def Recorte (H x h y g : ℕ) :=
  ∃d≤H,d≤h ∧ ∃k≤H,k≤g ∧ iterar d x=iterar k y

variable {H R x y h g P t z d k : ℕ} {V : ℕ → ℕ}

theorem recorta (a : Carta V P x h) (b : Fila V P z)
    (c : 3^R ∣ P) (u : h≤d) (v : d≤h+R)
    (p : iterar d (sube V t x)=sube V t z) : ∃i≤h,iterar i x=z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sumar,termina a] at p
  have f : 3^j ∣ V z*t := dvd_mul_of_dvd_left
    (dvd_trans (pow_dvd_pow 3 (by omega : j≤R)) (dvd_trans c b.2.2.1)) _
  have m : z*(V 1*t)≤V z*t := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right t b.2.2.2
  exact antes a ((regreso b.1 m f p) ▸ ciclo j)

theorem puro (a : Carta V P x h) (b : Carta V P y g)
    (c : 3^R ∣ P) (u : H≤h+R) (v : H≤g+R) (t : ℕ) :
    Contacto H (sube V t x) (sube V t y) ↔ Recorte H x h y g := by
  constructor
  · rintro ⟨d,l,k,s,p⟩
    by_cases m : d≤h
    · rw [corre a m] at p
      by_cases n : k≤g
      · rw [corre b n] at p
        exact ⟨d,l,m,k,s,n,(iguales (a.2.2.1 d m) (b.2.2.1 k n) t).mp p⟩
      obtain ⟨j,i,q⟩ := recorta b (a.2.2.1 d m) c (by omega) (s.trans v) p.symm
      exact ⟨d,l,m,j,by omega,i,q.symm⟩
    by_cases n : k≤g
    · rw [corre b n] at p
      obtain ⟨j,i,q⟩ := recorta a (b.2.2.1 k n) c (by omega) (l.trans u) p
      exact ⟨j,by omega,i,k,s,n,q⟩
    exact ⟨h,by omega,le_rfl,g,by omega,le_rfl,a.2.1.trans b.2.1.symm⟩
  rintro ⟨d,l,m,k,s,n,p⟩
  exact ⟨d,l,k,s,by rw [corre a m,corre b n,p]⟩

theorem exacto (a : Carta V P x h) (b : Carta V P y g)
    (c : 3^R ∣ P) (u : H≤h+R) (v : H≤g+R) (t : ℕ) :
    Contacto H (sube V t x) (sube V t y) ↔ Contacto H x y := by
  have z := puro a b c u v 0
  simp only [sube,mul_zero,add_zero] at z
  exact (puro a b c u v t).trans z.symm

end CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun
#print axioms CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun.recorta
#print axioms CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun.puro
#print axioms CodexBAvocetasNingunEnlaceNuevoTrasLaMetaComun.exacto
