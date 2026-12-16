/- Clasificación por la primera fecha alcanzada entre todos los visitantes. -/
import AusenciaTercero
namespace OrdenTercero
open Salidas RachaDerecha DosTrasRacha ArbolSalida ClasesTercero AusenciaTercero
open CuatroPares ProgresionesVisitante

def Primera (k s : Nat) :=
    (∃ A j, Sitio k A ∧ j≤24 ∧ iterar j A=iterar (s+3) (81*k+20)) ∧
    ∀ A j i, Sitio k A → j≤24 → i<s+3 → iterar j A≠iterar i (81*k+20)

theorem altura {k s F : Nat} (e : Rama k s F) (h : k%8=0 ∨ k%8=2 ∨ k%32=15) :
    (s=0 ∧ k%8=0 ∧ F%4=1) ∨ (s=0 ∧ k%8=2 ∧ F%4=3) ∨ (s=2 ∧ k%32=15 ∧ F%4=1) := by
  have l := FamiliasTercero.corta e h
  obtain ⟨v,t,o,rfl⟩ := e
  rcases h with r|r|r
  · have a : v=648*(k/8)+21 ∧ s=0 := by
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega
    exact Or.inl ⟨a.2,r,by rw [a.1,a.2]; omega⟩
  · have a : v=648*(k/8)+183 ∧ s=0 := by
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega
    exact Or.inr (Or.inl ⟨a.2,r,by rw [a.1,a.2]; omega⟩)
  have a : v=648*(k/32)+309 ∧ s=2 := by
    rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> omega
  exact Or.inr (Or.inr ⟨a.2,r,by rw [a.1,a.2]; omega⟩)

theorem parametros {s F x : Nat} {c : Codigo} (h : c ∈ primeras)
    (e : Rama (c.2*x+c.1) s F) :
    s=alto c ∧ 4*iterar (s+2) (81*(c.2*x+c.1)+20)+1=factor c*F := by
  have n := datos.2.2.2 c h
  clear h
  have w := umbral e
  unfold alto factor
  rcases n with ⟨r,t⟩|⟨r,t⟩|⟨r,t⟩
  · have k : (c.2*x+c.1)%8=0 := by rw [Nat.add_mod,Nat.mul_mod,t]; simp [r]
    have := altura e (Or.inl k)
    rw [if_neg (show c.1%32≠15 by omega),if_neg (show c.1%8≠2 by omega)]
    omega
  · have k : (c.2*x+c.1)%8=2 := by rw [Nat.add_mod,Nat.mul_mod,t]; simp [r]
    have := altura e (Or.inr (Or.inl k))
    rw [if_neg (show c.1%32≠15 by omega),if_pos r]
    omega
  have k : (c.2*x+c.1)%32=15 := by rw [Nat.add_mod,Nat.mul_mod,t]; simp [r]
  have := altura e (Or.inr (Or.inr k))
  rw [if_pos r,if_neg (show c.1%8≠2 by omega)]
  omega

theorem sin_antes {k s F : Nat} (g : 0<k) (e : Rama k s F) (v : Visita k primeras) :
    ∀ A j i, Sitio k A → j≤24 → i<s+3 → iterar j A≠iterar i (81*k+20) := by
  obtain ⟨c,h,x,rfl⟩ := v
  rw [Nat.add_comm c.1] at g e ⊢
  obtain ⟨rfl,t⟩ := (show alto c=s ∧ _ from ⟨(parametros h e).1.symm,(parametros h e).2⟩)
  intro A j i a b u y
  obtain ⟨d,z⟩ := Nat.exists_eq_add_of_le (show i≤alto c+2 by omega)
  have f : iterar (j+d) A=iterar (alto c+2) (81*(c.2*x+c.1)+20) := by
    rw [sumar,y,← sumar,← z]
  obtain ⟨v,l,_,rfl⟩ := e
  rw [← f] at t
  have eq := congrArg (2^(alto c) * ·) t
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_left_comm _ (factor c),
    Nat.mul_left_comm _ (3^_),← l,Nat.mul_left_comm (factor c) (3^_),← Nat.mul_assoc (3^_)] at eq
  have p : Vale x (iterar (j+d) A) (AusenciaTercero.raiz c) := by
    unfold Vale AusenciaTercero.raiz
    dsimp
    rw [eq, Nat.mul_add 81, Nat.add_assoc, Nat.mul_add _ (81*(c.2*x)),
      ← Nat.mul_assoc,← Nat.mul_assoc]
  obtain ⟨r,m,_⟩ := cubre g a (alto c+26) 0 (j+d) _ (by
    change 0<2^alto c*4
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)) (by omega) p
  rw [vacias c h] at m
  contradiction

theorem corta {r l : Nat} (p : (fila 81 20 19 l).a=81*531441)
    (q : (fila 81 20 19 l).b=81*r+20) (b : l<r) (x : Nat) :
    ∃ A, Sitio (r+38263752*x) A ∧ iterar 19 A=81*(r+38263752*x)+20 := by
  have h := traslacion 81 20 19 l (72*x)
  rw [p,q] at h
  refine ⟨_,Or.inr ⟨2^19*(72*x)+l,by omega,rfl⟩,?_⟩
  omega

theorem anteriores {k : Nat} (p : Visita k tempranas) :
    ∃ A, Sitio k A ∧ iterar 19 A=81*k+20 := by
  obtain ⟨c,h,x,rfl⟩ := p
  simp only [tempranas,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact corta (r:=28759400) (l:=28372309) (by decide) (by decide) (by decide) x
  · exact corta (r:=29848880) (l:=29447125) (by decide) (by decide) (by decide) x
  · exact corta (r:=18087488) (l:=17844037) (by decide) (by decide) (by decide) x
  exact corta (r:=31883408) (l:=31454269) (by decide) (by decide) (by decide) x

theorem caracterizacion {k s F : Nat} (g : 0<k) (e : Rama k s F) :
    Primera k s ↔ Visita k primeras := by
  constructor
  · rintro ⟨⟨A,j,a,b,y⟩,f⟩
    have w : Nueva k A s j := ⟨a,y,fun _ => f A (j-1) (s+2) a (by omega) (by omega)⟩
    obtain ⟨c,h,x,t⟩ := (proyectar g e).mpr ⟨A,j,w,b⟩
    have n : c ∉ tempranas := by
      intro v
      obtain ⟨B,l,r⟩ := anteriores (k:=k) ⟨c,v,x,t⟩
      exact f B 19 0 l (by decide) (by omega) r
    exact ⟨c,List.mem_filter.mpr ⟨h,decide_eq_true n⟩,x,t⟩
  intro p
  refine ⟨?_,sin_antes g e p⟩
  obtain ⟨c,h,t⟩ := p
  obtain ⟨A,j,w,b⟩ := (proyectar g e).mp ⟨c,(List.mem_filter.mp h).1,t⟩
  exact ⟨A,j,w.1,b,w.2.1⟩

/- Borde del reloj fijo. La primera fecha pasa de tres a cero con un paso más. -/
theorem ejemplo :
    Primera 135362528 0 ∧
    iterar 21 (81*66770299+20)=iterar 3 (81*135362528+20) ∧
    105513559<135362528 ∧ iterar 25 (81*105513559+20)=81*135362528+20 := by
  have e : Rama 135362528 0 10964364789 := ⟨10964364789,by decide,by decide,by decide⟩
  refine ⟨(caracterizacion (by decide) e).mpr ?_,by decide +kernel⟩
  exact ⟨(3565160,4251528),by decide +kernel,31,by decide⟩

#print axioms ejemplo
#print axioms sin_antes
#print axioms anteriores
#print axioms caracterizacion
end OrdenTercero
