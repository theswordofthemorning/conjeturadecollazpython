import CodexBFichaCorta

/- Codex B · Composición de enlaces. Cada producto representa
   tanto las trayectorias como la progresión de todas sus filas. -/
namespace CodexBUnionCorta
open Salidas Reinicios IgualdadIdentitaria CodexBArranque CodexBNudoDeV
open CodexBFichaCorta CodexBBalanzaV CodexBVSinRepetir CodexBAjusteEnlace
open CodexBUltimoBrazo (V)
open CodexBTramosAltos CodexBPrimeraV
open CodexBCincoDescartes (Descarta)
attribute [local irreducible] T iterar peso camino QuinceMenos.pendientes
variable {r s t x y z a b u v : ℕ} {f g : Ficha}

def une (f g : Ficha) : Ficha :=
  ⟨f.bits+g.bits,f.tritos+g.tritos,fun x y=>∃ z, f.relacion x z ∧ g.relacion z y⟩

structure Cadena (r s : ℕ) (f : Ficha) : Prop where
  enlace : Enlace r s f.bits f.tritos f.relacion
  binario : 0<f.bits
  sube : 2^f.bits<3^f.tritos
  padres : ∀ {x y}, f.relacion x y → En r x ∧ En s y
  largo : ∀ {x y}, f.relacion x y → Largo (f.bits+f.tritos) x y
  termino : ∀ {x y}, f.relacion x y → 3^f.tritos*x<2^f.bits*y
  saldo : ∀ {x y z w}, f.relacion x y → f.relacion z w → Balance f.bits f.tritos x y z w

theorem base (p : Correcta r s f) : Cadena r s f :=
  ⟨p.enlace,p.binario,p.sube,p.padres,fun m=>uno (p.corto m),p.termino,p.saldo⟩

theorem compuesta (p : Correcta r t f) (q : Cadena t s g) : Cadena r s (une f g) := by
  unfold une
  constructor
  · exact compone p.enlace q.enlace (fun _ _ _ c d=>⟨_,c,d⟩)
  · dsimp only;have := p.binario;omega
  · dsimp only
    rw [pow_add,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt p.sube q.sube
  · rintro x y ⟨z,a,b⟩
    exact ⟨(p.padres a).1,(q.padres b).2⟩
  · rintro x y ⟨z,a,b⟩
    dsimp only
    rw [show f.bits+g.bits+(f.tritos+g.tritos)=f.bits+f.tritos+(g.bits+g.tritos) by omega]
    exact antepone (p.corto a) (q.largo b)
  · rintro x y ⟨z,a,b⟩
    dsimp only
    rw [pow_add,pow_add]
    calc
      _ = 3^g.tritos*(3^f.tritos*x) := by ring
      _ < 3^g.tritos*(2^f.bits*z) := Nat.mul_lt_mul_of_pos_left (p.termino a) (by positivity)
      _ = 2^f.bits*(3^g.tritos*z) := by ring
      _ < 2^f.bits*(2^g.bits*y) := Nat.mul_lt_mul_of_pos_left (q.termino b) (by positivity)
      _ = _ := by ring
  rintro x y z w ⟨_,a,b⟩ ⟨_,c,d⟩
  exact pega (p.saldo a c) (q.saldo b d)

def Exacta (r s : ℕ) (f : Ficha) (u v : ℕ) :=
  u<2^f.bits ∧ v<3^f.tritos ∧ ∀ i j, f.relacion (P r i) (P s j) ↔
    ∃ n, i=u+2^f.bits*n ∧ j=v+3^f.tritos*n

theorem exacta (p : Cadena r s f) : ∃ u v, Exacta r s f u v := by
  obtain ⟨u,l,v,k,g⟩ := p.enlace
  have e : f.relacion (P r u) (P s v) := by simpa only [mul_zero,add_zero] using g 0
  refine ⟨u,v,l,k,fun i j=>⟨fun w=>CodexBFilaExactaV.serie l (quita (p.saldo e w)),?_⟩⟩
  rintro ⟨n,rfl,rfl⟩
  exact g _

theorem fila (p : Exacta r s f u v) (n : ℕ) :
    f.relacion (P r (u+2^f.bits*n)) (P s (v+3^f.tritos*n)) :=
  (p.2.2 _ _).mpr ⟨n,rfl,rfl⟩

theorem cero (p : Exacta r s f u v) : f.relacion (P r u) (P s v) := by
  simpa only [mul_zero,add_zero] using fila p 0

theorem unica (p : Exacta r s f u v) (q : Exacta r s f a b) : a=u ∧ b=v := by
  obtain ⟨n,h,e⟩ := (p.2.2 _ _).mp (cero q)
  have g : a%2^f.bits=u := by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.1]
  have l : b%3^f.tritos=v := by rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.1]
  exact ⟨(Nat.mod_eq_of_lt q.1).symm.trans g,(Nat.mod_eq_of_lt q.2.1).symm.trans l⟩

theorem encuentro (p : Cadena r s f) (c : f.relacion x y) :
    Par (V y) x y (f.bits+f.tritos) 0 ∧ Descarta y x ∧
    Alto x (V y) (f.bits+f.tritos+1) ∧ Alto y (V y) 1 ∧
    camino (f.bits+f.tritos) (V x)=V y ∧
    ∀ i j, i<j → j≤f.bits+f.tritos+1 → camino i x≠camino j x := by
  have e := cuatro (p.padres c).1
  have a : 0<x := by omega
  have b := p.largo c
  obtain ⟨j,h,g,d⟩ := da b a
  refine ⟨j,h,g,d,?_,fun _ _ l u=>simple b a l u⟩
  have t := g.1
  rwa [add_comm,camino_suma,show camino 1 x=V x by
    rw [camino_mas_uno,camino,paso_impar (by omega),V]] at t

end CodexBUnionCorta
#print axioms CodexBUnionCorta.compuesta
#print axioms CodexBUnionCorta.exacta
#print axioms CodexBUnionCorta.unica
#print axioms CodexBUnionCorta.encuentro
