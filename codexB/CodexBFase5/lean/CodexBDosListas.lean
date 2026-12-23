import CodexBLotePrefijo

/- Codex B · Mismo precio, mismo reloj, misma progresión, misma cima.
   Una lista de nombres se conserva y otra lista se pierde. -/
namespace CodexBDosListas
open Salidas Reinicios CodexBArbolCima CodexBPrecioPrefijo CodexBEntradasFijas
open CodexBPatronPrefijo CodexBPatronCoste CodexBRecuperaV CodexBPiesPerdidos
open CodexBLotePrefijo CodexBConstanteClase
variable {a A J K b i j w x h d k c m : ℕ} {u v : ℝ}

def Doble (a J K b h : ℕ) (u v : ℝ) :=
  ∃ i w, u<coste i w ∧ coste i w<v ∧
    Lista a J K b i w h (Conserva b) ∧ Lista a J K b i w h (Falta b)

theorem retenidas (p : 0<a) (s : Cabe a J v) (g : Conserva b x) (e : Llega b j x)
    (l : Lote x (iterar J a) (peso J a+K) (m+k) (c+d) h)
    (t : coste (J+c) (peso J a+m)*coste (d+j) (k+peso j x)<v) :
    Lista a J K b ((J+c)+(d+j)) ((peso J a+m)+(k+peso j x)) h (Conserva b) := by
  have n := chica s t
  rw [←producto,←add_assoc,←add_assoc m] at n
  rw [←producto] at t
  rw [add_assoc J,add_assoc (peso J a),←add_assoc c,←add_assoc m] at t ⊢
  exact antepone p l (fun i v=>t.trans_le (s _ v.le)) (fun _ f=>queda g e f n) (.inl rfl)

theorem perdidas (p : 0<a) (s : Cabe a J v) (l : Copia a J K A)
    (n : Patron A J c m) (o : 0<m)
    (e : Llega b j x) (f : 2^d*x<3^k*(b+1))
    (w : Lote x (iterar (J+c) A) (peso (J+c) A+K) k d h)
    (r : 1<coste (d+j) (k+peso j x))
    (t : coste (J+c) (peso J a+m)*coste (d+j) (k+peso j x)<v)
    (z : coste (J+c) (peso J a+m)*coste (d+j) (k+peso j x)<coste (J+c) (peso J a+m)*(3/2)) :
    Lista a J K b ((J+c)+(d+j)) ((peso J a+m)+(k+peso j x)) h (Falta b) := by
  have q := antes l s t
  obtain ⟨g,_⟩ := final n o
  obtain ⟨y,h⟩ := l
  have u : peso J A=peso J a := by rw [h];exact (prefijo _ _ _ _).2 _ le_rfl
  rw [u] at g
  rw [←g] at q ⊢
  rw [←g,←producto] at z
  conv at z => rhs; rw [g,←u]
  simp only [←producto] at q
  exact hereda (antepone (by omega) w (corte n q z) (fun _ v=>sale e f v r)
    (.inr rfl)) ⟨y,h⟩ (by omega)


theorem doble (p : 0<a) (g : iterar J a%3=2) (q : 0<K) (s : Cabe a J v)
    (t : 0≤u) (r : u<v) (w : x%3≠0) (y : 1<razon x i) :
    ∃ B, 0<B ∧ ∀ b h, Conserva b x → B*128^h≤b+1 → Doble a J K b h u v := by
  obtain ⟨c,m,o,l,d,z,f,j⟩ := diseno a J t r y
  obtain ⟨A,h,n⟩ := CodexBPatronPrefijo.elige a J K l
  obtain ⟨B,F⟩ := muchos g (by omega : 0<peso J a+K)
  obtain ⟨D,G⟩ := muchos (final n o).2 (by omega : 0<peso (J+c) A+K)
  obtain ⟨R,T,V⟩ := CodexBEntradasFijas.elige (by omega : 0<x) zero_le_one z f (4*m+B+D)
  refine ⟨R,T,?_⟩
  intro b h' a' f'
  obtain ⟨i,k⟩ := CodexBPrimerExceso.hasta (CodexBCapasV.zona a')
  obtain ⟨u,v,e,r,t,w',g'⟩ := V _ _ _ k f'
  obtain ⟨y,j,q⟩ := j _ w' g'
  refine ⟨J+c+(v+i),peso J a+m+(u+peso i x),by rw [producto];exact y,by rw [producto];exact j,?_,?_⟩
  · exact retenidas p s a' k (F _ (m+u) (c+v) h' w (by omega) (by omega)) j
  exact perdidas p s h n o k t (G _ _ _ _ w e (by omega)) w' j q

end CodexBDosListas

#print axioms CodexBDosListas.retenidas
#print axioms CodexBDosListas.perdidas
#print axioms CodexBDosListas.doble

