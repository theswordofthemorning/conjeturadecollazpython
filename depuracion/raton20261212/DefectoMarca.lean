/- Todas las comparaciones con un centro que llega se deciden a una sola fecha. -/
import NuevasMarcas
import PlazoPotencia

namespace Extensiones
open Salidas TresUnos Copa PruebaM

def Comparten (i b : Nat) := ∃ m, marca m i=marca m b

def EnUno (b t d : Nat) :=
  iterar t (U b)=1 ∧ 4*b+2*peso t (U b)=t+d

def Defecto (b d : Nat) := ∃ t, EnUno b t d

def fecha (d : Nat) := 4*d+d%2

theorem positivo_u {b : Nat} (hb : 0<b) : 0<U b := by
  have := Nat.pow_le_pow_right (by decide : 0<9) hb
  have := nueve b
  omega

theorem recortar {t b : Nat} (hb : 0<b) (he : iterar t (U b)=1) :
    ∃ m, m≤t ∧ iterar m (U b)=1 ∧
    5*m+13≤16*b+8*peso m (U b) := by
  obtain ⟨m,hm,hi,hu⟩ := VerticePotencia.truncar (positivo_u hb) t
  have hv : 2^15*(U b)^5≤2^(16*b) := by
    have h : (8*U b)^5≤(9^b)^5 := Nat.pow_le_pow_left (by have := nueve b; omega) 5
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm b,Nat.pow_mul] at h
    rw [Nat.pow_mul,show 2^15=8^5 by decide]
    exact Nat.le_trans h (Nat.pow_le_pow_left (by decide) b)
  have hs := Nat.mul_le_mul_left (2^15) hu
  rw [←Nat.pow_add,Nat.mul_left_comm (2^15)] at hs
  have hl := Nat.le_trans hs (Nat.mul_le_mul_left _ hv)
  rw [←Nat.pow_add] at hl
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hl
  exact ⟨m,hm,hi.elim (fun h => h.symm ▸ he) id,by omega⟩

theorem vueltas {t k b : Nat} (ht : t≤k) (he : iterar t (U b)=1) :
    iterar k (U b)=(k-t)%2+1 ∧
    peso k (U b)=peso t (U b)+(k-t+1)/2 := by
  conv => lhs; lhs; rw [←Nat.add_sub_of_le ht,sumar,he,(uno _).1]
  conv => rhs; lhs; rw [←Nat.add_sub_of_le ht,InicioTernario.peso_suma,he,(uno _).2]
  exact ⟨rfl,rfl⟩

theorem constante {t k b : Nat} (he : iterar t (U b)=1) (hf : iterar k (U b)=1) :
    2*peso k (U b)+t=2*peso t (U b)+k := by
  rcases Nat.le_total t k with h|h
  · have := vueltas h he
    omega
  have := vueltas h hf
  omega

theorem existe_defecto {b : Nat} (hb : 0<b) (hh : Llega (U b)) : ∃ d, Defecto b d := by
  obtain ⟨t,he⟩ := hh
  obtain ⟨m,_,hi,hu⟩ := recortar hb he
  exact ⟨4*b+2*peso m (U b)-m,m,hi,by omega⟩

theorem unico_defecto {b d e : Nat} (hd : Defecto b d) (he : Defecto b e) : d=e := by
  obtain ⟨t,ht,hu⟩ := hd
  obtain ⟨u,hv,hw⟩ := he
  have := constante ht hv
  omega

theorem limite_defecto {b d : Nat} (hb : 0<b) (hh : Defecto b d) :
    4*b+13≤5*d ∧ ∃ m, m+13≤4*d ∧ EnUno b m d := by
  obtain ⟨t,he,hp⟩ := hh
  obtain ⟨m,_,hi,hu⟩ := recortar hb he
  have := constante he hi
  exact ⟨by omega,m,by omega,hi,by omega⟩

theorem probar {b d : Nat} (hb : 0<b) : Defecto b d ↔ EnUno b (fecha d) d := by
  constructor
  · intro hh
    obtain ⟨_,m,hm,he,hp⟩ := limite_defecto hb hh
    have hv := vueltas (by unfold fecha; omega : m≤fecha d) he
    unfold fecha at *
    exact ⟨by omega,by omega⟩
  exact fun hh => ⟨_,hh⟩

theorem determinar {i b d : Nat} (hi : 0<i) (hb : 0<b) (hd : Defecto i d) :
    Comparten i b ↔ Defecto b d := by
  constructor
  · rintro ⟨m,he⟩
    obtain ⟨t,ht,hp⟩ := hd
    let k := t+2*m
    have hv := vueltas (by unfold k; omega : t≤k) ht
    have hg := conservar (by unfold k; omega : m≤k) he
    simp only [marca,Prod.mk.injEq] at hg
    unfold k at *
    exact ⟨_,by rw [←hg.1]; omega,by omega⟩
  intro hh
  have ha := (probar hi).mp hd
  have hc := (probar hb).mp hh
  refine ⟨fecha d,?_⟩
  simp only [EnUno,marca,Prod.mk.injEq] at ha hc ⊢
  exact ⟨ha.1.trans hc.1.symm,by omega⟩

theorem sin_espera {i b d : Nat} (hi : 0<i) (hb : 0<b) (hd : Defecto i d) :
    Comparten i b ↔ 4*b+13≤5*d ∧ marca (fecha d) i=marca (fecha d) b := by
  constructor
  · intro he
    have hh := (determinar hi hb hd).mp he
    have ha := (probar hi).mp hd
    have hc := (probar hb).mp hh
    refine ⟨(limite_defecto hb hh).1,?_⟩
    simp only [EnUno,marca,Prod.mk.injEq] at ha hc ⊢
    exact ⟨ha.1.trans hc.1.symm,by omega⟩
  exact fun h => ⟨_,h.2⟩

#print axioms recortar
#print axioms constante
#print axioms existe_defecto
#print axioms unico_defecto
#print axioms limite_defecto
#print axioms probar
#print axioms determinar
#print axioms sin_espera
end Extensiones
