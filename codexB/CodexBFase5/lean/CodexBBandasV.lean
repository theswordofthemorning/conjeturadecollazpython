import CodexBRangoPrecio

/- Codex B · Llenado de una banda racional de precios inversos.
   Todos los sitios producidos son cimas 2 mod 6, tienen el mismo
   reloj y peso y pasan por un mismo entero fijado previamente. -/
namespace CodexBBandasV
open Salidas Reinicios CodexBArbolCima CodexBPrimerExceso CodexBTroncoPar
open CodexBRangoPrecio CodexBRamasPares CodexBIdentidad IgualdadIdentitaria Finset
variable {p q r s x y i j k h t d K b n : ℕ}

def Banda (b p q r s h : ℕ) := ∃ i w, Entre p q r s w i ∧
  ∃ S : Finset ℕ, 4^h≤S.card ∧ ∀ z∈S, z%6=2 ∧ Llega b i z ∧ peso i z=w

theorem cubre (e : Llega b j x) (v : Entra x k d y) (a : 2^d*x<3^k*(b+1)) :
    Llega b (d+j) y ∧ peso (d+j) y=peso j x+k := by
  obtain ⟨_,f,u,g,_⟩ := v
  refine ⟨⟨by rw [sumar,f,e.1],?_⟩,by rw [Cota.sumaPeso,u,f,add_comm]⟩
  intro i l
  rcases le_or_gt i d with h|h
  · exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ((g _ h).trans_lt a))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [sumar,f]
  exact e.2 _ (by omega)

theorem desde (f : x%3≠0) (a : 0<p) (c : 0<q) (m : p*s<r*q) (g : Cubre x i r s) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 → Banda b p q r s h := by
  obtain ⟨A,u,v⟩ := ajusta (by omega : 0<x) a c m g
  refine ⟨A,u,?_⟩
  intro b h w l
  obtain ⟨j,e⟩ := hasta w
  obtain ⟨t,d,z,r',q'⟩ := v _ _ _ e l
  obtain ⟨S,k,f⟩ := muchas f z
  refine ⟨d+j,_,by rw [add_comm d];exact q',S,?_,fun z h=>⟨(f z h).1,cubre e (f z h) r'⟩⟩
  exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) k

def Alcanza (x r s : ℕ) := ∃ y i, Identicos x y ∧ y%3≠0 ∧ Cubre y i r s

theorem todas (a : 0<p) (c : 0<q) (m : p*s<r*q) (g : Alcanza x r s) :
    ∃ A, 0<A ∧ ∀ b h, Zona b x → A*128^h≤b+1 → Banda b p q r s h := by
  obtain ⟨y,i,t,f,w⟩ := g
  obtain ⟨A,u,v⟩ := desde f a c m w
  obtain ⟨k,j,e⟩ := (shortcut x y).mp t
  refine ⟨A+2^k*x+2^j*y,by omega,?_⟩
  intro b h r l
  have z := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans l
  exact v b h (CodexBMarcasComunes.despues e.symm (by omega) (by omega) r)
    ((Nat.mul_le_mul_right _ (by omega : A≤A+2^k*x+2^j*y)).trans l)

theorem entrada (g : Banda b p q r s h) :
    ∃ y i, y%6=2 ∧ Llega b i y ∧ p*3^peso i y<q*2^i := by
  obtain ⟨i,w,e,S,k,f⟩ := g
  obtain ⟨y,t⟩ := card_pos.mp ((by positivity : 0<4^h).trans_le k)
  obtain ⟨u,g,r⟩ := f y t
  exact ⟨y,i,u,g,by rw [r];exact e.1⟩

theorem existe (v : Zona b x) (e : Llega b i y) : Identicos x y := by
  obtain ⟨j,t,_⟩ := hasta v
  exact (shortcut x y).mpr ⟨j,i,t.trans e.1.symm⟩

end CodexBBandasV

#print axioms CodexBBandasV.desde
#print axioms CodexBBandasV.todas
#print axioms CodexBBandasV.entrada
