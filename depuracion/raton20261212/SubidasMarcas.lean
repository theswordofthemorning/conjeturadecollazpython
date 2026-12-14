/- Las subidas tampoco cruzan el prefijo de la trayectoria contraria. -/
import DobleMarcas

namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PruebaM

def Apartar (l : Nat) := ∀ a c q : Nat, 0<q → q≤30*l*l →
  3^c < 3^a*2^q → 3^a*2^q ≤ 2^(l/8)*(3^a*2^q-3^c)

theorem en_subida {a t : Nat} (ht : t≤a) :
    iterar t (M a)+1=3^t*2^(a-t) := by
  rw [subida ht,Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos _))]

theorem dos_subidas {a b t u : Nat} (ht : t≤a) (hu : u≤b)
    (he : iterar t (M a)=iterar u (M b)) : a=b := by
  have hh := congrArg (fun x => x+1) he
  change iterar t (M a)+1=iterar u (M b)+1 at hh
  rw [en_subida ht,en_subida hu] at hh
  have hi := NucleoPositivo.separar_potencias hh
  rw [hi] at hh
  have hz := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hh
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz)
  have hq := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq hz.symm)
  omega

theorem separar_mixto {a d t u l : Nat} (ha : Apartar l) (ht : t<a)
    (hq : u+(a-t)≤30*l*l)
    (hx : 2^(l/8)*3^u ≤ 2^u*(iterar u (Z d)+1)) :
    iterar t (M a)≠iterar u (Z d) := by
  intro he
  have hh := InicioTernario.cotas u (Z d)
  have hm : 2^u*(iterar u (Z d)+1)=3^t*2^(u+(a-t)) := by
    rw [←he,en_subida (by omega),Nat.pow_add,Nat.mul_left_comm]
  have hl : 3^(peso u (Z d)+d) ≤ 2^u*(iterar u (Z d)+1) := by
    rw [Nat.pow_add,←suma_uno d]
    exact hh.1
  have hr : 2^u*(iterar u (Z d)+1)<3^(peso u (Z d)+d)+3^u := by
    rw [Nat.pow_add,←suma_uno d,Nat.mul_add (3^_),Nat.mul_one]
    have := Nat.pow_pos (by decide : 0<3) (n:=peso u (Z d))
    omega
  rw [hm] at hx hl hr
  have hp : 0<u+(a-t) := by omega
  have hn : 3^(peso u (Z d)+d)≠3^t*2^(u+(a-t)) := by
    intro hh
    have hy := NucleoPositivo.separar_potencias (i:=peso u (Z d)+d) (p:=0)
      (j:=t) (q:=u+(a-t)) (by simpa using hh)
    omega
  have hu := ha t (peso u (Z d)+d) _ hp hq (by omega)
  have hv : 3^t*2^(u+(a-t))-3^(peso u (Z d)+d)<3^u := by omega
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos _)) (Nat.le_trans hx hu)

theorem desde_arriba {l b f u : Nat} (hl : 40≤l) (hb : l≤2*b+l/4)
    (hf : f=2*b-1 ∨ f=2*b) (hu : u≤horizonte b l)
    (hs : l≤peso (horizonte b l) (U b)) :
    2^(l/8)*3^u ≤ 2^u*(iterar u (Z f)+1) := by
  have hc := cimas_u (by omega : 0<b) hf
  have hy := (peso_crece (by omega : u≤3+horizonte b l) (Z f)).2
  rw [InicioTernario.peso_suma,hc] at hy
  have hv : l/8+u≤peso u (Z f)+f := by unfold horizonte at *; omega
  apply Nat.le_trans _ (InicioTernario.cotas u (Z f)).1
  rw [suma_uno,←Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
    (by rw [←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hv)

theorem desde_abajo {l b f t u : Nat} (hl : 40≤l) (hb : l≤2*b+l/4)
    (hf : f=2*b-1 ∨ f=2*b) (ht : t<f) (hu : u≤horizonte b l) :
    2^(l/8)*3^u ≤ 2^u*(iterar t (M f)+1) := by
  have hv : 5*(l/8)+8*u≤5*(u+f) := by unfold horizonte at hu; omega
  have hw : 2^(l/8)*3^u≤2^(u+f) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
        Nat.mul_comm (l/8) 5,Nat.mul_comm u 5,Nat.mul_comm (u+f) 5,
        Nat.pow_mul 3 5]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _))
    rw [←Nat.pow_mul,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hv
  apply Nat.le_trans hw
  rw [Nat.pow_add,en_subida (by omega)]
  apply Nat.mul_le_mul_left
  have hi := Nat.mul_le_mul_right (2^(f-t)) (Nat.pow_le_pow_left (by decide : 2≤3) t)
  rwa [←Nat.pow_add,Nat.add_sub_of_le (by omega : t≤f)] at hi

theorem completo {l : Nat} (hl : 40≤l) (ha : Afuera l) (hd : Apartar l) :
    ∃ b, l≤2*b+l/4 ∧ b≤6*l*l+l ∧
      ∀ e f t u, 0<e → e≤2*b-2 → (f=2*b-1 ∨ f=2*b) →
      t≤e+horizonte b l → u≤f+horizonte b l → iterar t (M e)≠iterar u (M f) := by
  obtain ⟨b,hb,hu,hn,hs⟩ := primera_larga (by omega : 0<l)
  have hv : horizonte b l≤15*l*l := by
    have ht := Nat.le_mul_of_pos_right l (by omega : 0<l)
    unfold horizonte
    simp only [Nat.mul_assoc] at hu ⊢
    omega
  have hw : horizonte b l+horizonte b l≤30*l*l := by
    rw [Nat.mul_assoc] at hv ⊢
    omega
  refine ⟨b,hb,hu,?_⟩
  intro e f t u he he' hf ht hu' hx
  have hp : f≤horizonte b l := by unfold horizonte; omega
  by_cases h1 : t<e
  · by_cases h2 : u<f
    · have := dos_subidas (Nat.le_of_lt h1) (Nat.le_of_lt h2) hx
      omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h2)
    rw [sumar,cima] at hx
    exact separar_mixto hd h1 (by omega) (desde_arriba hl hb hf (by omega : v≤horizonte b l) hs) hx
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
  rw [sumar,cima] at hx
  by_cases h2 : u<f
  · have hh := desde_abajo hl hb hf h2 (by omega : w≤horizonte b l)
    rw [←hx] at hh
    exact separar_mixto hd h2 (by omega) hh hx.symm
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h2)
  rw [sumar,cima] at hx
  let i := (e+1)/2
  have hi : 0<i ∧ i<b ∧ (e=2*i-1 ∨ e=2*i) := by unfold i; omega
  have heq : iterar w (U i)=iterar v (U b) := by
    rw [←cimas_u hi.1 hi.2.2,←cimas_u (by omega : 0<b) hf,←sumar,←sumar,
        Nat.add_comm 3 w,Nat.add_comm 3 v,sumar,sumar v 3,hx]
  exact hn i hi.1 hi.2.1 (elegir_tiempos ha rfl hv hs (by omega) (by omega) heq).2

#print axioms dos_subidas
#print axioms separar_mixto
#print axioms desde_arriba
#print axioms desde_abajo
#print axioms completo
end Extensiones
