import CodexBPesoComun

/- Codex B · El reloj y el peso son comunes incluso al variar todos
   los residuos a una precisión mixta fijada de antemano. -/
namespace CodexBRelojComun
open Salidas Reinicios CodexBEntradasFijas CodexBPatronCoste CodexBPesoComun
open CodexBConstanteClase CodexBRecuperaV CodexBArbolCima CodexBCapasV
open CodexBDobleMarca Finset
variable {x b J K i h M : ℕ} {u v : ℝ}

def Conjunto (M J K b h : ℕ) (u v : ℝ) := ∃ i w, u<coste i w ∧ coste i w<v ∧
  ∀ a, 0<a → a≤M → Ambas a J K b i w h

theorem diseno (J : ℕ) (l : 0≤u) (f : u<v) (s : 1<razon x i) :
    ∃ c m, 0<m ∧ m≤c ∧ ∃ d : ℝ, 1<d ∧ d≤razon x i ∧ ∀ w : ℝ, 1<w → w<d →
      let W:=coste (largo J+c) (J+1+m)
      u<W*w ∧ W*w<v ∧ W*w<W*(3/2) := by
  obtain ⟨A,_,z,_⟩ := iguala 1 J 1
  have g := CodexBPatronCoste.diseno A (largo J) l f s
  rwa [z] at g

theorem simultaneas (t : 0≤u) (r : u<v) (p : v≤banda J)
    (w : x%3≠0) (y : 1<razon x i) (M K : ℕ) :
    ∃ B, 0<B ∧ ∀ b h, Conserva b x → B*128^h≤b+1 → Conjunto M J K b h u v := by
  obtain ⟨c,m,o,l,d,z,f,j⟩ := diseno J t r y
  choose! L g using (fun a (h : 0<a)=>prepara h o l J K)
  obtain ⟨R,T,V⟩ := CodexBEntradasFijas.elige (by omega : 0<x) zero_le_one z f
    ((Icc 1 M).sup L)
  refine ⟨R,T,?_⟩
  intro b h a' f'
  obtain ⟨i,e⟩ := CodexBPrimerExceso.hasta (zona a')
  obtain ⟨k,q,m',n,t,w',g'⟩ := V _ _ _ e f'
  obtain ⟨y,j,v⟩ := j _ w' g'
  refine ⟨largo J+c+(q+i),J+1+m+(k+peso i x),by rw [CodexBPrecioPrefijo.producto];exact y,
    by rw [CodexBPrecioPrefijo.producto];exact j,?_⟩
  intro a l u
  exact g _ l x b i q k h w a' e m' ((Nat.add_le_add_left
    (le_sup (f:=L) (mem_Icc.mpr ⟨l,u⟩)) _).trans n) t w' (j.trans_le p) v

theorem comun (a : 0<x) (t : 0≤u) (r : u<v) (p : v≤banda J) (M K : ℕ) :
    ∃ B, 0<B ∧ ∀ b h, Marca x b → B*128^h≤b+1 → Conjunto M J K b h u v := by
  obtain ⟨i,w⟩ := CodexBPerdidasV.primer a
  obtain ⟨j,l⟩ := margen (BasesPadres.positivo i x a)
  obtain ⟨B,f,m⟩ := simultaneas t r p (by omega) l M K
  refine ⟨B+2^i*x,by omega,?_⟩
  intro b h z v
  have c := (Nat.le_mul_of_pos_right _ (by positivity : 0<128^h)).trans v
  exact m b h (posterior a z (by omega))
    ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans v)

theorem residuos (a : 0<x) (J K : ℕ) :
    ∃ B, 0<B ∧ ∀ b h, Marca x b → B*128^h≤b+1 →
      ∃ i w, ∀ r, 0<r → r≤2^J*3^K → Ambas r J K b i w h := by
  obtain ⟨B,p,f⟩ := comun a le_rfl (by unfold banda;positivity : 0<banda J) le_rfl (2^J*3^K) K
  refine ⟨B,p,?_⟩
  intro b h t r
  obtain ⟨i,w,_,_,g⟩ := f b h t r
  exact ⟨i,w,g⟩

end CodexBRelojComun

#print axioms CodexBRelojComun.simultaneas
#print axioms CodexBRelojComun.comun
#print axioms CodexBRelojComun.residuos

